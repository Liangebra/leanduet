"""Cache admission must respect the native environment throughout elaboration."""
import unittest
from unittest.mock import patch

from server import incremental_native_draft


class NativeEnvironmentAdmissionTests(unittest.TestCase):
    def test_downgrade_before_solving_never_runs_lean(self):
        with patch("native_environment.prepare_project_imports"), patch(
            "native_environment.environment_revision",
            return_value={"epoch": "e", "reusable": False},
        ), patch("semantic.draft_discourse") as solve:
            with self.assertRaisesRegex(ValueError, "environment changed"):
                incremental_native_draft({}, None, None, "e")
            solve.assert_not_called()

    def test_downgrade_during_solving_rejects_same_epoch(self):
        with patch("native_environment.prepare_project_imports"), patch(
            "native_environment.environment_revision",
            side_effect=[{"epoch": "e", "reusable": True},
                         {"epoch": "e", "reusable": False}],
        ), patch("semantic.draft_discourse", return_value={}), patch(
            "lean_lsp.close_native_draft"
        ) as close:
            with self.assertRaisesRegex(ValueError, "during elaboration"):
                incremental_native_draft({}, None, None, "e")
            close.assert_called_once()

    def test_explicit_uncached_request_uses_cold_solver(self):
        with patch("native_environment.prepare_project_imports"), patch(
            "native_environment.environment_revision",
            return_value={"epoch": "e", "reusable": False},
        ), patch("semantic.draft_discourse", return_value={"complete": False}) as solve:
            result = incremental_native_draft({}, None, None, "e:uncached:1")
            self.assertFalse(result["environment"]["reusable"])
            self.assertEqual(result["execution"]["provider"], "Lean CLI")
            solve.assert_called_once_with({}, None)

    def test_reusable_epoch_change_rejects_result(self):
        with patch("native_environment.prepare_project_imports"), patch(
            "native_environment.environment_revision",
            side_effect=[{"epoch": "e", "reusable": True},
                         {"epoch": "f", "reusable": True}],
        ), patch("semantic.draft_discourse", return_value={}), patch(
            "lean_lsp.close_native_draft"
        ):
            with self.assertRaisesRegex(ValueError, "during elaboration"):
                incremental_native_draft({}, None, None, "e")
