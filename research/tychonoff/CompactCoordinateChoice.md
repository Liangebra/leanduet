# Alexander 子基路线：从紧性到逐坐标选点（独立中文自述，非教材引文）

依赖 Mathlib.Topology.Compactness.Compact。

**定理** alexander_compact_coordinate_choice
给定 I：\(Type\)。
给定 X：\(I \to Type\)。
实例 topology：\(\forall i : I, TopologicalSpace (X i)\)。
实例 compact：\(\forall i : I, CompactSpace (X i)\)。
给定 F：\(\forall i : I, Set (Set (X i))\)。
假设 closed：\(\forall i : I, \forall U : Set (X i), U \in F i \to IsClosed U\)。
假设 finiteInter：\(\forall i : I, \forall Q : Set (Set (X i)), Q \subseteq F i \to Set.Finite Q \to Set.Nonempty (Set.sInter Q)\)。
证明目标：\(\exists p : (\forall j : I, X j), \forall i : I, p i \in Set.sInter (F i)\)。

**证明**
局部引理 each：\(\forall i : I, \exists y : X i, y \in Set.sInter (F i)\)
  证明
    任取 i。
    建立 closedHere：\(\forall U : Set(X(i)), U \in F(i) \to IsClosed(U)\) | closed i。
    建立 finiteHere：\(\forall Q : Set(Set(X(i))), Q \subseteq F(i) \to Set.Finite(Q) \to Set.Nonempty(Set.sInter(Q))\) | finiteInter i。
    结论：\(\exists y : X(i), y \in Set.sInter(F(i))\) | CompactSpace.nonempty_sInter using closedHere, finiteHere。
结论：\(\exists p : (\forall j : I, X(j)), \forall i : I, p(i) \in Set.sInter(F(i))\) | Classical.axiomOfChoice using each。
