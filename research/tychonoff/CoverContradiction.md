# Alexander 子基路线：覆盖矛盾（独立中文自述，非教材引文）

依赖 Mathlib.Data.Set.Basic。

**定理** alexander_cover_contradiction
给定 I：\(Type\)。
给定 X：\(I \to Type\)。
给定 C：\(\forall i : I, Set (X i) \to Prop\)。
给定 x：\(\forall i : I, X(i)\)。
假设 cover：\(\exists i : I, \exists U : Set (X i), C i U \land x i \in U\)。
假设 avoid：\(\forall i : I, \forall U : Set (X i), C i U \to \neg (x i \in U)\)。
证明目标：\(False\)。

**证明**
由 cover 取 i，记 hi。
由 hi 取 U，记 hU。
建立 hc：\(C(i,U)\) | hU.left。
建立 hx：\(x(i) \in U\) | hU.right。
建立 hn：\(\neg (x(i) \in U)\) | avoid i U hc。
结论：\(False\) | hn hx。
