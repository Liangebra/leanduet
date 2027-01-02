abstract Duet = {
  flags startcat = Sentence ;
  cat Sentence ; Ref ;
  fun
    Named : String -> Ref ;
    Symmetry, LeftPart, RightPart, UnspecifiedPart : Ref -> Sentence ;
    Transitivity, Conjunction : Ref -> Ref -> Sentence ;
    Define, Assume, FixObject : Ref -> String -> Sentence ;
    Claim, Witness, Conclude : String -> Sentence ;
}
