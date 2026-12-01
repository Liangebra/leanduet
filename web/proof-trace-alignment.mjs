/**
 * Build conservative correspondence candidates between Lean's source trace and
 * an extracted proof tree. Shared names are evidence for navigation, not proof
 * that a source tactic and a proof-term node have the same mathematical role.
 */
export function alignProofTrace(proofTree, tactics) {
  const proofNodes = [];
  const visit = (node) => {
    if (!node || typeof node !== 'object') return;
    proofNodes.push(node);
    for (const child of node.children || []) visit(child);
  };
  visit(proofTree);

  const localHypothesesByName = new Map();
  for (const node of proofNodes) {
    if (node.kind !== 'hypothesis' || typeof node.term !== 'string') continue;
    const name = node.term.trim();
    const scope = Array.isArray(node.scope) ? node.scope : [];
    if (!name || !scope.some((item) => item.name === name)) continue;
    if (!localHypothesesByName.has(name)) localHypothesesByName.set(name, []);
    localHypothesesByName.get(name).push(node);
  }

  let unique = 0;
  let ambiguous = 0;
  let withoutEvidence = 0;
  const alignments = (tactics || []).map((tactic, tacticIndex) => {
    const declarationRefs = new Set(tactic.referencedDeclarations || []);
    const localRefs = new Set((tactic.referencedLocals || []).map((local) =>
      `${local.contextIndex ?? '?'}\u0000${local.name ?? ''}`));
    const localNames = new Set((tactic.referencedLocals || []).map((local) => local.name));
    const exactLocalBindingNames = new Set();
    for (const node of proofNodes) {
      if (node.kind !== 'hypothesis' || typeof node.term !== 'string') continue;
      const name = node.term.trim();
      if ((Array.isArray(node.scope) ? node.scope : []).some((item) =>
        item.name === name && Number.isInteger(item.contextIndex) &&
        localRefs.has(`${item.contextIndex}\u0000${name}`))) {
        exactLocalBindingNames.add(name);
      }
    }
    const matches = [];

    for (const node of proofNodes) {
      const reference = typeof node.reference === 'string' ? node.reference : null;
      if (reference && declarationRefs.has(reference)) {
        matches.push({proofPath: node.path, evidence: 'shared-declaration', reference});
      }
      if (node.kind !== 'hypothesis' || typeof node.term !== 'string') continue;
      const name = node.term.trim();
      if (!name || name.includes(' ') || name.includes('\n')) continue;
      const scope = Array.isArray(node.scope) ? node.scope : [];
      const binding = scope.find((item) => item.name === name &&
        Number.isInteger(item.contextIndex) &&
        localRefs.has(`${item.contextIndex}\u0000${name}`));
      const nameFallback = !binding && !exactLocalBindingNames.has(name) && localNames.has(name) &&
        localHypothesesByName.get(name)?.includes(node);
      if (binding || nameFallback) matches.push({
        proofPath: node.path,
        evidence: binding ? 'shared-local-binding' : 'local-name-candidate',
        reference: name,
        ...(binding ? {contextIndex: binding.contextIndex} : {}),
      });
    }

    const byPath = new Map();
    for (const match of matches) {
      if (!match.proofPath) continue;
      const existing = byPath.get(match.proofPath);
      if (existing) {
        if (!existing.evidence.includes(match.evidence)) existing.evidence.push(match.evidence);
        if (!existing.references.includes(match.reference)) existing.references.push(match.reference);
      } else byPath.set(match.proofPath, {
        proofPath: match.proofPath,
        evidence: [match.evidence],
        references: [match.reference],
      });
    }

    const candidates = [...byPath.values()];
    const status = candidates.length === 1 ? 'unique_candidate' :
      candidates.length > 1 ? 'ambiguous_candidates' : 'no_shared_evidence';
    if (status === 'unique_candidate') unique++;
    else if (status === 'ambiguous_candidates') ambiguous++;
    else withoutEvidence++;
    return {
      tacticIndex,
      sourceRange: tactic.sourceRange || null,
      syntax: tactic.syntax || '',
      status,
      candidates,
      note: 'Candidate links use shared elaborated references, exact local binding identities, or a unique local name in the proof tree; they are navigation aids, not certified mathematical-step alignments.',
    };
  });

  return {
    schema: 1,
    proofTreeAvailable: proofNodes.length > 0,
    summary: {tactics: alignments.length, unique, ambiguous, withoutEvidence},
    alignments,
  };
}
