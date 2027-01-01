# 映射保持集合包含关系

依赖 Mathlib.Data.Set.Image。

**定理** image_monotone_by_witness
给定 A：\(Type\)。
给定 B：\(Type\)。
给定 f：\(A \to B\)。
给定 S：\(Set A\)。
给定 T：\(Set A\)。
假设 hsub：\(\forall x : A, x \in S \to x \in T\)。
证明目标：\(\forall y : B, y \in (f '' S) \to y \in (f '' T)\)。

**证明**
任取 y。
假设 hy。
建立 sourceImage：\(y \in (f '' S) \iff \exists x : A, x \in S \land f(x) = y\) | Set.mem_image using f, S, y。
建立 hex：\(\exists x : A, x \in S \land f(x) = y\) | sourceImage.mp using hy。
由 hex 取 x，记 hx。
建立 hs：\(x \in S\) | hx.left。
建立 heq：\(f(x) = y\) | hx.right。
建立 ht：\(x \in T\) | hsub x hs。
局部引理 imageWitness：\(\exists z : A, z \in T \land f(z) = y\)
  证明
    构造见证 x
      见证性质
        分解合取目标
          第一子目标
            结论：\(x \in T\) | ht。
          第二子目标
            结论：\(f(x) = y\) | heq。
建立 targetImage：\(y \in (f '' T) \iff \exists z : A, z \in T \land f(z) = y\) | Set.mem_image using f, T, y。
结论：\(y \in (f '' T)\) | targetImage.mpr using imageWitness。
