concrete DuetChi of Duet = open StructuralChi, ResChi, Prelude in {
  flags coding = utf8 ;
  lincat Sentence, Ref = SS ;
  oper joinRefs : SS -> SS -> Str = \x,y -> x.s ++ (and_Conj.s ! CPhr CNPhrase).s2 ++ y.s ;
  lin
    Named x = x ;
    Symmetry h = ss ("由" ++ h.s ++ "及等式的对称性") ;
    UnspecifiedPart h = ss ("取" ++ h.s ++ "的一项") ;
    LeftPart h = ss ("取" ++ h.s ++ "的左合取项") ;
    RightPart h = ss ("取" ++ h.s ++ "的右合取项") ;
    Transitivity h k = ss ("由" ++ joinRefs h k ++ "及等式的传递性") ;
    Conjunction h k = ss ("合取" ++ joinRefs h k) ;
    Define x v = ss ("定义" ++ x.s ++ "为" ++ v.s) ;
    Assume h p = ss ("假设" ++ h.s ++ ":" ++ p.s) ;
    FixObject x a = ss ("任取" ++ x.s ++ ":" ++ a.s) ;
    Claim p = ss ("命题" ++ p.s) ;
    Witness x = ss ("取见证" ++ x.s) ;
    Conclude p = ss ("故" ++ p.s) ;
}
