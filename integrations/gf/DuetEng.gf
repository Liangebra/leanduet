concrete DuetEng of Duet = open Prelude in {
  lincat Sentence, Ref = SS ;
  lin
    Named x = x ;
    Symmetry h = ss ("by symmetry of" ++ h.s) ;
    UnspecifiedPart h = ss ("take a conjunct of" ++ h.s) ;
    LeftPart h = ss ("take the left conjunct of" ++ h.s) ;
    RightPart h = ss ("take the right conjunct of" ++ h.s) ;
    Transitivity h k = ss ("by transitivity of" ++ h.s ++ "and" ++ k.s) ;
    Conjunction h k = ss ("combine" ++ h.s ++ "and" ++ k.s) ;
    Define x v = ss ("define" ++ x.s ++ "as" ++ v.s) ;
    Assume h p = ss ("assume" ++ h.s ++ ":" ++ p.s) ;
    FixObject x a = ss ("fix" ++ x.s ++ ":" ++ a.s) ;
    Claim p = ss ("claim" ++ p.s) ;
    Witness x = ss ("choose witness" ++ x.s) ;
    Conclude p = ss ("therefore" ++ p.s) ;
    OrLeft x = ss ("introduce left disjunct from" ++ x.s) ;
    OrRight x = ss ("introduce right disjunct from" ++ x.s) ;
    Forward x y = ss ("apply" ++ x.s ++ "forward to" ++ y.s) ;
    Backward x y = ss ("apply" ++ x.s ++ "backward to" ++ y.s) ;
    Contradiction x = ss ("conclude from contradiction" ++ x.s) ;
    Composition x y = ss ("compose outer" ++ x.s ++ "with inner" ++ y.s) ;
    CompactImage x y = ss ("take compact image by" ++ x.s ++ "and" ++ y.s) ;
    CompactUnion x y = ss ("take compact union by" ++ x.s ++ "and" ++ y.s) ;
    LeChain x y = ss ("chain inequalities" ++ x.s ++ "and" ++ y.s) ;
}
