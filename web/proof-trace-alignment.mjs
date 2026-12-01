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

  const traceEntries = tactics || [];
  const alignments = traceEntries.map((tactic, tacticIndex) => {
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
    return {
      tacticIndex,
      sourceRange: tactic.sourceRange || null,
      syntax: tactic.syntax || '',
      status,
      candidates,
      note: 'Candidate links use shared elaborated references or local-name candidates; they are navigation aids, not certified mathematical-step alignments.',
    };
  });

  // InfoTree often records both a compound `by`/sequence node and the nested
  // leaf tactic that actually consumes a hypothesis. If both observations
  // point to the same proof node and reference, retain the link only on the
  // smallest source span. Keep the enclosing source rows for navigation.
  const strictlyContains = (outer, inner) => outer && inner &&
    Number.isInteger(outer.startByte) && Number.isInteger(outer.endByte) &&
    Number.isInteger(inner.startByte) && Number.isInteger(inner.endByte) &&
    outer.startByte <= inner.startByte && inner.endByte <= outer.endByte &&
    (outer.startByte < inner.startByte || inner.endByte < outer.endByte);
  for (let outerIndex = 0; outerIndex < alignments.length; outerIndex++) {
    const outer = alignments[outerIndex];
    if (!outer.candidates.length) continue;
    const outerRefs = new Set(outer.candidates.flatMap((candidate) => candidate.references));
    for (let innerIndex = 0; innerIndex < alignments.length; innerIndex++) {
      if (innerIndex === outerIndex || !strictlyContains(
        traceEntries[outerIndex]?.sourceRange, traceEntries[innerIndex]?.sourceRange)) continue;
      const inner = alignments[innerIndex];
      if (!inner.candidates.length) continue;
      const innerByPath = new Map(inner.candidates.map((candidate) => [candidate.proofPath, candidate]));
      outer.candidates = outer.candidates.filter((candidate) => {
        const nested = innerByPath.get(candidate.proofPath);
        return !nested || !nested.references.some((reference) => outerRefs.has(reference));
      });
      if (!outer.candidates.length) {
        outer.status = 'no_shared_evidence';
      } else {
        outer.status = outer.candidates.length === 1 ? 'unique_candidate' : 'ambiguous_candidates';
      }
    }
  }

  const summary = {tactics: alignments.length, unique: 0, ambiguous: 0, withoutEvidence: 0};
  for (const alignment of alignments) {
    if (alignment.status === 'unique_candidate') summary.unique++;
    else if (alignment.status === 'ambiguous_candidates') summary.ambiguous++;
    else summary.withoutEvidence++;
  }

  return {
    schema: 1,
    proofTreeAvailable: proofNodes.length > 0,
    summary,
    alignments,
  };
}
