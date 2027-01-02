/* MathGloss repository license
Copyright (c) GitHub, Inc.

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
*/
// Generated with integrations/mathgloss/import.py --reviewed. Lexical candidates only.
export const mathGloss={
 "source": "https://github.com/MathGloss/MathGloss",
 "revision": "b8f659605486f80f2816515f525af2c395c711fa",
 "license": "MIT (repository), external sources retain their own terms",
 "sha256": "933a72820fe7ede53a803b750a480def205677e5722ae5f9589b0d1d9bf832b2",
 "entries": [
  {
   "qid": "Q1046291",
   "declaration": "IsTopologicalGroup",
   "en": "topological group",
   "zh": "拓扑群",
   "symbol": "",
   "conditions": "给定群与拓扑，乘法与取逆连续。",
   "related": [
    "Q179899",
    "Q170058"
   ],
   "documentation": "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Algebra/Group/Defs.html#IsTopologicalGroup",
   "status": "candidate"
  },
  {
   "qid": "Q1172412",
   "declaration": "Field",
   "en": "field",
   "zh": "域",
   "symbol": "𝔽",
   "conditions": "非零元素构成乘法交换群。",
   "related": [],
   "documentation": "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Field/Defs.html#Field",
   "status": "candidate"
  },
  {
   "qid": "Q1194212",
   "declaration": "RingHom",
   "en": "ring morphism",
   "zh": "环同态",
   "symbol": "→+*",
   "conditions": "保持零、单位、加法及乘法。",
   "related": [],
   "documentation": "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Ring/Hom/Defs.html#RingHom",
   "status": "candidate"
  },
  {
   "qid": "Q1491995",
   "declaration": "ConnectedSpace",
   "en": "connectedness",
   "zh": "连通空间",
   "symbol": "",
   "conditions": "非空，不能分成两个不交的非空开集。",
   "related": [],
   "documentation": "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Connected/Basic.html#ConnectedSpace",
   "status": "candidate"
  },
  {
   "qid": "Q1514741",
   "declaration": "Set",
   "en": "set",
   "zh": "集合",
   "symbol": "",
   "conditions": "指定元素类型。",
   "related": [],
   "documentation": "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Set/Defs.html#Set",
   "status": "candidate"
  },
  {
   "qid": "Q15846555",
   "declaration": "CompleteSpace",
   "en": "completeness",
   "zh": "完备空间",
   "symbol": "",
   "conditions": "每个柯西滤子收敛。",
   "related": [],
   "documentation": "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/UniformSpace/Cauchy.html#CompleteSpace",
   "status": "candidate"
  },
  {
   "qid": "Q161172",
   "declaration": "Ring",
   "en": "ring",
   "zh": "环",
   "symbol": "",
   "conditions": "乘法有单位，满足分配律。",
   "related": [],
   "documentation": "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Ring/Defs.html#Ring",
   "status": "candidate"
  },
  {
   "qid": "Q170058",
   "declaration": "Continuous",
   "en": "continuous function",
   "zh": "连续映射",
   "symbol": "C(X,Y)",
   "conditions": "给定两端拓扑，目标中每个开集的原像都是开集。",
   "related": [
    "Q179899"
   ],
   "documentation": "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Defs/Basic.html#Continuous",
   "status": "candidate"
  },
  {
   "qid": "Q179899",
   "declaration": "TopologicalSpace",
   "en": "topological space",
   "zh": "拓扑空间",
   "symbol": "τ",
   "conditions": "指定开集族，包含全集，对有限交及任意并封闭。",
   "related": [
    "Q170058"
   ],
   "documentation": "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Defs/Basic.html#TopologicalSpace",
   "status": "candidate"
  },
  {
   "qid": "Q180953",
   "declaration": "MetricSpace",
   "en": "metric space",
   "zh": "度量空间",
   "symbol": "d",
   "conditions": "距离满足正定性、对称性和三角不等式。",
   "related": [
    "Q179899"
   ],
   "documentation": "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/MetricSpace/Defs.html#MetricSpace",
   "status": "candidate"
  },
  {
   "qid": "Q18848",
   "declaration": "Module",
   "en": "module",
   "zh": "模",
   "symbol": "",
   "conditions": "指定标量半环及加法交换幺半群。",
   "related": [],
   "documentation": "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Module/Defs.html#Module",
   "status": "candidate"
  },
  {
   "qid": "Q208237",
   "declaration": "Monoid",
   "en": "monoid",
   "zh": "幺半群",
   "symbol": "",
   "conditions": "结合运算及双侧单位元。",
   "related": [],
   "documentation": "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Group/Defs.html#Monoid",
   "status": "candidate"
  },
  {
   "qid": "Q3754530",
   "declaration": "IsClosedMap",
   "en": "closed map",
   "zh": "闭映射",
   "symbol": "",
   "conditions": "每个闭集的像为闭集。",
   "related": [],
   "documentation": "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Defs/Basic.html#IsClosedMap",
   "status": "candidate"
  },
  {
   "qid": "Q466109",
   "declaration": "Subgroup",
   "en": "subgroup",
   "zh": "子群",
   "symbol": "≤",
   "conditions": "包含单位元，对乘法和取逆封闭。",
   "related": [],
   "documentation": "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Group/Subgroup/Defs.html#Subgroup",
   "status": "candidate"
  },
  {
   "qid": "Q56653513",
   "declaration": "IsOpenMap",
   "en": "open map",
   "zh": "开映射",
   "symbol": "",
   "conditions": "每个开集的像为开集。",
   "related": [],
   "documentation": "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Defs/Basic.html#IsOpenMap",
   "status": "candidate"
  },
  {
   "qid": "Q83478",
   "declaration": "Group",
   "en": "group",
   "zh": "群",
   "symbol": "",
   "conditions": "幺半群中每个元素可逆。",
   "related": [],
   "documentation": "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Group/Defs.html#Group",
   "status": "candidate"
  },
  {
   "qid": "Q929536",
   "declaration": "Subring",
   "en": "subring",
   "zh": "子环",
   "symbol": "",
   "conditions": "含单位元，对加法、取负及乘法封闭。",
   "related": [],
   "documentation": "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Ring/Subring/Defs.html#Subring",
   "status": "candidate"
  }
 ]
};
