# Alexander 子基路线：固定坐标的有限交（独立中文自述，非教材引文）

依赖 Mathlib.Data.Set.Finite.Basic。

**定理** alexander_finite_intersection
给定 I：\(Type\)。
给定 X：\(I \to Type\)。
给定 F：\(\forall k : I, Set (Set (X k))\)。
假设 noCover：\(\forall k : I, \forall S : Set (Set (X k)), S \subseteq F k \to Set.Finite S \to \neg (\forall p : (\forall j : I, X j), \exists U : Set (X k), U \in S \land p k \in U)\)。
证明目标：\(\forall i : I, \forall Q : Set (Set (X i)), Q \subseteq F i \to Set.Finite Q \to \exists y : X i, \forall U : Set (X i), U \in Q \to \neg (y \in U)\)。

**证明**
任取 i。
任取 Q。
假设 hsub。
假设 hfinite。
局部引理 miss：\(\exists p : (\forall j : I, X(j)), \forall U : Set(X(i)), U \in Q \to \neg (p(i) \in U)\)
  证明
    经典反证 noMiss
      矛盾
        局部引理 covers：\(\forall p : (\forall j : I, X(j)), \exists U : Set(X(i)), U \in Q \land p(i) \in U\)
          证明
            任取 p。
            经典反证 noMember
              矛盾
                局部引理 outside：\(\exists z : (\forall j : I, X(j)), \forall U : Set(X(i)), U \in Q \to \neg (z(i) \in U)\)
                  证明
                    构造见证 p
                      见证性质
                        任取 U。
                        假设 hU。
                        假设 hpU。
                        局部引理 hit：\(\exists V : Set(X(i)), V \in Q \land p(i) \in V\)
                          证明
                            构造见证 U
                              见证性质
                                分解合取目标
                                  第一子目标
                                    结论：\(U \in Q\) | hU。
                                  第二子目标
                                    结论：\(p(i) \in U\) | hpU。
                        结论：\(False\) | noMember hit。
                结论：\(False\) | noMiss outside。
        结论：\(False\) | noCover i Q hsub hfinite covers。
由 miss 取 p，记 hp。
令 y：\(X(i)\) := \(p(i)\)。
构造见证 y
  见证性质
    任取 U。
    假设 hU。
    结论：\(\neg (y \in U)\) | hp U hU。
