# Tychonoff 乘积定理：Alexander 子基路线

> 独立撰写的开发样例，展示一种传统中文证明路线；不是张德学教材的引文。

**定理** 设 \(I\) 为任意指标集，\((X_i)_{i\in I}\) 是一族紧拓扑空间。赋予乘积
\(X=\prod_{i\in I}X_i\) 乘积拓扑，则 \(X\) 是紧空间。

**证明** 若 \(I=\varnothing\)，则空指标集上的乘积是单点空间，因而紧。以下设 \(I\ne\varnothing\)。
对每个 \(i\in I\)，记 \(\pi_i:X\to X_i\) 为坐标投影。由乘积拓扑的定义，所有
形如 \(\pi_i^{-1}(U)\)（其中 \(U\subseteq X_i\) 开）的集合构成 \(X\) 的一个开子基。
根据 Alexander 子基定理，只需证明：每个由这类子基开集组成的开覆盖都有有限子覆盖。

反设有一个这样的覆盖 \(\mathcal U\)，但它没有有限子覆盖。此时 \(X\) 必非空：若
\(X=\varnothing\)，空子族的并已等于 \(X\)，会构成有限子覆盖，与反设矛盾。因此每个
\(X_i\) 非空；特别地，下面有限交性质中的空有限子族也成立。固定 \(i\in I\)，考察所有满足
\(\pi_i^{-1}(U)\in\mathcal U\) 的开集 \(U\subseteq X_i\) 的补集 \(X_i\setminus U\)。记这族
闭集为
\[
\mathcal F_i=\{X_i\setminus U:\pi_i^{-1}(U)\in\mathcal U\}
\]
它具有有限交性质。事实上，任取其中有限多个，设对应的子基开集为
\(\pi_i^{-1}(U_1),\ldots,\pi_i^{-1}(U_n)\)。它们不可能覆盖整个乘积空间；因此可以选取
一点 \(x=(x_j)_{j\in I}\)，使得 \(x\notin\pi_i^{-1}(U_k)\) 对每个 \(k\) 都成立。于是
\(x_i\in X_i\setminus U_k\) 对每个 \(k\) 都成立，有限多个补集的交非空。

由于 \(X_i\) 紧，这些闭集的总交非空。故对每个 \(i\in I\)，可选取
\(x_i\in\bigcap_{\pi_i^{-1}(U)\in\mathcal U}(X_i\setminus U)\)。这里使用选择公理，将这些
坐标组成乘积点 \(x=(x_i)_{i\in I}\)。然而 \(\mathcal U\) 覆盖 \(X\)，所以 \(x\) 属于某个
子基开集 \(\pi_i^{-1}(U)\in\mathcal U\)，从而 \(x_i\in U\)；这与坐标 \(x_i\) 的选取满足
\(x_i\in X_i\setminus U\) 矛盾。

所以每个子基开覆盖都有有限子覆盖。由 Alexander 子基定理，乘积空间 \(X\) 紧。 □

这段中文叙述对应 `TychonoffAlexander.lean` 中 `compactSpace_generateFrom` 的开覆盖路线，
以及逐坐标构造闭集族、验证有限交性质、逐坐标选点的证明。文件不调用 Mathlib 的
`isCompact_pi_infinite`、`isCompact_univ_pi` 或 `Pi.compactSpace`。自然语言到代码的自动
生成和源码定位仍未实现；当前两个文件是后续转换器与验收语料的数学参考样例。
