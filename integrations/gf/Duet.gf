abstract Duet = {
  flags startcat = Sentence ;
  cat Sentence ; Ref ;
  fun
    Named : String -> Ref ;
    Symmetry, LeftPart, RightPart, UnspecifiedPart : Ref -> Sentence ;
    Transitivity, Conjunction : Ref -> Ref -> Sentence ;
    Define, Assume, FixObject : Ref -> String -> Sentence ;
    Claim, Witness, Conclude : String -> Sentence ;
    OrLeft : Ref -> Sentence ;
    OrRight : Ref -> Sentence ;
    Forward : Ref -> Ref -> Sentence ;
    Backward : Ref -> Ref -> Sentence ;
    Contradiction : Ref -> Sentence ;
    Composition : Ref -> Ref -> Sentence ;
    CompactImage : Ref -> Ref -> Sentence ;
    CompactUnion : Ref -> Ref -> Sentence ;
    LeChain : Ref -> Ref -> Sentence ;
}
