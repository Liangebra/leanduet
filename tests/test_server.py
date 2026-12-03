import json
import threading
import unittest
from http.server import ThreadingHTTPServer
import urllib.error
import urllib.request
from unittest.mock import patch
from types import SimpleNamespace
from server import check_source, ai_request, Handler, MAX_TRACE_SOURCE
class CheckerTests(unittest.TestCase):
    def test_rejects_incomplete_proof(self):
        self.assertEqual(check_source('theorem t : True := by sorry')['status'],'rejected')
    @patch('server.shutil.which', return_value='/usr/bin/lean')
    @patch('server.subprocess.run', return_value=SimpleNamespace(returncode=0, stdout='sorry\n', stderr=''))
    def test_placeholder_words_in_documentation_or_output_are_ordinary_text(self, *_):
        source = '-- No sorry or admit is needed.\n#eval "sorry"\ntheorem t : True := trivial'
        self.assertEqual(check_source(source)['status'], 'passed')

    @patch('server.shutil.which',return_value=None)
    def test_unavailable(self,_):
        self.assertEqual(check_source('theorem t : True := by trivial')['status'],'unavailable')
    @patch('server.shutil.which',return_value='/usr/bin/lean')
    @patch('server.subprocess.run',return_value=SimpleNamespace(returncode=1,stdout='',stderr='error'))
    def test_error(self,*_):
        self.assertEqual(check_source('bad')['status'],'failed')
    @patch('server.shutil.which',return_value='/usr/bin/lean')
    @patch('server.subprocess.run',return_value=SimpleNamespace(returncode=0,stdout='warning: declaration uses sorry',stderr=''))
    def test_warning(self,*_):
        self.assertEqual(check_source('theorem t : True := by trivial')['status'],'failed')
    @patch('server.shutil.which',return_value='/usr/bin/lean')
    @patch('server.subprocess.run',return_value=SimpleNamespace(returncode=0,stdout='',stderr=''))
    def test_pass(self,*_):
        self.assertEqual(check_source('theorem t : True := by trivial')['status'],'passed')
    @patch.dict('os.environ',{},clear=True)
    def test_ai_disabled(self):
        with self.assertRaises(ValueError): ai_request('x','y','explain')


class TraceApiTests(unittest.TestCase):
    def post(self, source, route='/api/trace', extra=None):
        payload=json.dumps({'source':source,**(extra or {})},ensure_ascii=False).encode('utf-8')
        with patch.object(Handler,'project',None):
            with ThreadingHTTPServer(('127.0.0.1',0),Handler) as httpd:
                thread=threading.Thread(target=httpd.serve_forever,daemon=True)
                thread.start()
                try:
                    host=f'127.0.0.1:{httpd.server_port}'
                    request=urllib.request.Request(
                        f'http://{host}{route}',
                        data=payload,
                        headers={
                            'Content-Type':'application/json',
                            'Origin':f'http://{host}',
                        },
                        method='POST',
                    )
                    try:
                        response=urllib.request.urlopen(request,timeout=5)
                    except urllib.error.HTTPError as error:
                        response=error
                    with response:
                        return response.code,json.loads(response.read().decode('utf-8'))
                finally:
                    httpd.shutdown()
                    thread.join(timeout=5)

    @patch('server.semantic.trace')
    def test_trace_route_returns_real_adapter_schema(self, trace):
        source='theorem t : True := by trivial -- λ'
        expected={'schema':1,'tactics':[{'syntax':'trivial'}]}
        trace.return_value=expected
        status,body=self.post(source)
        self.assertEqual(status,200)
        self.assertEqual(body,expected)
        trace.assert_called_once_with(source,None)

    @patch('server.semantic.trace')
    def test_trace_route_bounds_utf8_source_bytes(self, trace):
        source='界'*(MAX_TRACE_SOURCE//3+1)
        self.assertLessEqual(len(source),MAX_TRACE_SOURCE)
        self.assertGreater(len(source.encode('utf-8')),MAX_TRACE_SOURCE)
        status,body=self.post(source)
        self.assertEqual(status,400)
        self.assertIn('12 KiB',body['error'])
        trace.assert_not_called()

    @patch('server.ai_formalize_math_document')
    def test_math_formalization_route_passes_source_graph_and_project(self, formalize):
        source='## 命题\n\n普通中文证明。'
        graph={'format':'leanduet.math-discourse-candidates','version':1,'nodes':[]}
        expected={'schema':1,'verification':{'status':'not_checked'}}
        formalize.return_value=expected
        with patch.object(Handler,'project',None):
            status,body=self.post(source,'/api/math-formalize',{'discourse':graph})
        self.assertEqual(status,200)
        self.assertEqual(body,expected)
        formalize.assert_called_once_with(source,graph,None)

    @patch('server.check_source_with_axioms')
    def test_edited_candidate_audit_discovers_current_declaration_names(self, audit):
        source = "namespace Edited\ntheorem new_name : True := by trivial\nend Edited\n"
        audit.return_value = {'status': 'passed', 'axioms': []}
        status, body = self.post(source, '/api/check', {'auditCurrentSource': True})
        self.assertEqual(status, 200)
        self.assertEqual(body['status'], 'passed')
        audit.assert_called_once_with(source, ['Edited.new_name'], None)

    @patch('server.check_source_with_axioms')
    def test_edited_candidate_without_named_theorem_cannot_claim_audit(self, audit):
        status, body = self.post('def x := 1', '/api/check', {'auditCurrentSource': True})
        self.assertEqual(status, 400)
        self.assertIn('No supported named', body['error'])
        audit.assert_not_called()

    @patch('server.check_source_with_axioms')
    def test_check_route_runs_requested_axiom_audit_only_for_named_declarations(self, audit):
        source='theorem candidate : True := by trivial'
        expected={'status':'passed','axioms':[]}
        audit.return_value=expected
        with patch.object(Handler,'project',None):
            status,body=self.post(source,'/api/check',{'auditDeclarations':['candidate']})
        self.assertEqual(status,200)
        self.assertEqual(body,expected)
        audit.assert_called_once_with(source,['candidate'],None)


    @patch('server.semantic.declaration_signatures')
    def test_signature_route_uses_selected_revision(self, signatures):
        source='theorem t : True := True.intro'
        signatures.return_value={'schema':1,'entries':[]}
        status,body=self.post(source,'/api/declaration-signatures',{'names':['True.intro']})
        self.assertEqual(status,200)
        signatures.assert_called_once_with(['True.intro'],project=None,source=source)

    @patch('server.semantic.apply_declaration_plans')
    def test_application_route_preserves_order(self, apply):
        source='theorem t : True := True.intro'
        plans=[{'rule':'True.intro'}]
        apply.return_value={'schema':1,'results':[]}
        status,body=self.post(source,'/api/declaration-applications',{'path':'root','plans':plans})
        self.assertEqual(status,200)
        apply.assert_called_once_with(source,'root',plans,None)
