export const BUILTIN_PACKS = [
  {
    "id": "en",
    "label": "English",
    "words": {
      "assume": "Assume {name}",
      "introduce": "Introduce {name}",
      "instance": "Use the inferred type-class instance {name} of type",
      "have": "Intermediate claim {name}:",
      "witness": "Choose witness {name} of type",
      "let": "Set {name} with type",
      "apply": "Apply {name}",
      "obtain": " to obtain",
      "use": "Use {name}",
      "opaque": "Retain the unexpanded formal term",
      "function": "the displayed function",
      "edit": "Edit this inference",
      "hidden": "hidden steps",
      "limited": " (extraction limited)"
    },
    "grammar": {
      "prefix": [
        "by",
        "use",
        "apply"
      ],
      "using": [
        "using"
      ],
      "join": [
        "and"
      ],
      "establish": [
        "Establish"
      ],
      "conclude": [
        "Conclude"
      ],
      "automatic": [
        "automatic"
      ]
    },
    "schema": 1,
    "rules": {
      "Exists.intro": "Establish existence using the witness",
      "Exists.elim": "Eliminate the existential hypothesis",
      "Eq.rec": "Transport along equality",
      "Eq.ndrec": "Transport along equality",
      "And.intro": "Combine the two claims",
      "And.left": "Use the first conjunct",
      "And.right": "Use the second conjunct",
      "Or.inl": "Introduce the left disjunct",
      "Or.inr": "Introduce the right disjunct",
      "Eq.symm": "Use symmetry of equality",
      "Eq.trans": "Use transitivity of equality",
      "False.elim": "Eliminate the contradiction",
      "Iff.mp": "Use the forward implication",
      "Iff.mpr": "Use the reverse implication",
      "compactSpace_generateFrom": "Apply Alexander's subbasis theorem in open-cover form",
      "CompactSpace.nonempty_sInter": "Use the closed-set finite-intersection characterization of compactness",
      "IsOpen.isClosed_compl": "Use that the complement of an open set is closed",
      "generateFrom_iUnion": "Combine the generating families of the coordinate topologies",
      "induced_generateFrom_eq": "Generate the induced topology from preimages of open sets",
      "TopologicalSpace.generateFrom_setOfPred_isOpen": "Generate a topology from its open sets",
      "Set.finite_range": "Use that the image of a finite type is finite",
      "Set.mem_image": "Unpack membership in an image",
      "mem_sInter": "Unpack membership in an intersection",
      "mem_sUnion": "Unpack membership in a union",
      "mem_preimage": "Unpack membership in a preimage"
    },
    "aliases": {
      "Eq.symm": [
        "symmetry of equality"
      ],
      "Eq.trans": [
        "transitivity of equality"
      ],
      "And.intro": [
        "conjunction introduction"
      ],
      "And.left": [
        "first conjunct"
      ],
      "And.right": [
        "second conjunct"
      ],
      "Eq.mp": [
        "equality transport"
      ],
      "IsCompact.image": [
        "continuous image of a compact set"
      ],
      "Continuous.comp": [
        "composition of continuous functions"
      ],
      "le_trans": [
        "transitivity of order"
      ],
      "Subgroup.mul_mem": [
        "subgroup multiplication closure"
      ],
      "Submodule.add_mem": [
        "submodule addition closure"
      ],
      "map_add": [
        "additivity of a linear map"
      ]
    }
  },
  {
    "id": "zh",
    "label": "简体中文",
    "words": {
      "assume": "假设 {name}",
      "introduce": "任取 {name}",
      "instance": "采用隐式结构参数 {name}，其类型为",
      "have": "中间结论 {name}：",
      "witness": "选取见证 {name}，其类型为",
      "let": "令 {name} 为满足下列类型的对象：",
      "apply": "应用 {name}",
      "obtain": "，得到",
      "use": "使用 {name}",
      "opaque": "保留未展开的形式化项",
      "function": "所示函数",
      "edit": "编辑此推理",
      "hidden": "个已折叠步骤",
      "limited": "（提取未完整展开）"
    },
    "grammar": {
      "prefix": [
        "由",
        "利用",
        "应用"
      ],
      "using": [
        "使用",
        "利用假设"
      ],
      "join": [
        "和",
        "与"
      ],
      "establish": [
        "建立"
      ],
      "conclude": [
        "结论"
      ],
      "automatic": [
        "自动检索"
      ]
    },
    "schema": 1,
    "rules": {
      "Exists.intro": "利用所选见证证明存在性",
      "Exists.elim": "利用存在命题的消去规则",
      "Eq.rec": "沿等式进行运输",
      "Eq.ndrec": "沿等式进行运输",
      "And.intro": "合并两个结论",
      "And.left": "取合取命题的第一项",
      "And.right": "取合取命题的第二项",
      "Or.inl": "由左侧命题引入析取",
      "Or.inr": "由右侧命题引入析取",
      "Eq.symm": "利用等式的对称性",
      "Eq.trans": "利用等式的传递性",
      "False.elim": "由矛盾推出结论",
      "Iff.mp": "利用等价命题的正向蕴含",
      "Iff.mpr": "利用等价命题的反向蕴含",
      "compactSpace_generateFrom": "应用 Alexander 子基定理（开覆盖形式）",
      "CompactSpace.nonempty_sInter": "由紧空间闭集族的有限交性质",
      "IsOpen.isClosed_compl": "由开集的补集为闭集",
      "generateFrom_iUnion": "合并各坐标拓扑的生成族",
      "induced_generateFrom_eq": "由开集的原像生成诱导拓扑",
      "TopologicalSpace.generateFrom_setOfPred_isOpen": "由拓扑中的全体开集生成该拓扑",
      "Set.finite_range": "由有限类型上的像集有限",
      "Set.mem_image": "按像集的成员定义展开",
      "mem_sInter": "按交集的成员定义展开",
      "mem_sUnion": "按并族的成员定义展开",
      "mem_preimage": "按原像的成员定义展开"
    },
    "aliases": {
      "Eq.symm": [
        "等式对称性"
      ],
      "Eq.trans": [
        "等式传递性"
      ],
      "And.intro": [
        "合取引入"
      ],
      "And.left": [
        "合取左消去"
      ],
      "And.right": [
        "合取右消去"
      ],
      "Eq.mp": [
        "等式运输"
      ],
      "IsCompact.image": [
        "紧集的连续像"
      ],
      "Continuous.comp": [
        "连续映射的复合"
      ],
      "le_trans": [
        "序关系传递性"
      ],
      "Subgroup.mul_mem": [
        "子群乘法封闭性"
      ],
      "Submodule.add_mem": [
        "子模加法封闭性"
      ],
      "map_add": [
        "线性映射加法性"
      ]
    }
  },
  {
    "id": "ja",
    "label": "日本語",
    "words": {
      "assume": "仮定する {name}",
      "introduce": "任意に取る {name}",
      "instance": "推論される型クラスのインスタンス {name} を用いる（型：）",
      "have": "中間結論 {name}：",
      "witness": "証人を取る {name}、型は",
      "let": "型が次を満たす対象 {name} を取る：",
      "apply": "適用する {name}",
      "obtain": "、したがって",
      "use": "用いる {name}",
      "opaque": "未展開の形式項を保持する",
      "function": "表示された関数",
      "edit": "この推論を編集",
      "hidden": "件の折りたたまれた推論",
      "limited": "（抽出範囲に制限あり）"
    },
    "grammar": {
      "prefix": [],
      "using": [
        "を用いて",
        "を用い"
      ],
      "join": [
        "および",
        "及び"
      ],
      "establish": [
        "示す"
      ],
      "conclude": [
        "結論"
      ],
      "automatic": [
        "自動検索"
      ]
    },
    "schema": 1,
    "rules": {
      "Exists.intro": "選んだ証人によって存在を示す",
      "Exists.elim": "存在命題の消去規則を用いる",
      "Eq.rec": "等式による移送を行う",
      "Eq.ndrec": "等式による移送を行う",
      "And.intro": "二つの結論を連言にまとめる",
      "And.left": "連言の第一項を用いる",
      "And.right": "連言の第二項を用いる",
      "Or.inl": "左側の命題から選言を導く",
      "Or.inr": "右側の命題から選言を導く",
      "Eq.symm": "等式の対称性を用いる",
      "Eq.trans": "等式の推移性を用いる",
      "False.elim": "矛盾から結論を導く",
      "Iff.mp": "同値の順方向を用いる",
      "Iff.mpr": "同値の逆方向を用いる",
      "compactSpace_generateFrom": "Alexander の劣基定理（開被覆形）を適用する",
      "CompactSpace.nonempty_sInter": "コンパクト性の閉集合族に関する有限交性を用いる",
      "IsOpen.isClosed_compl": "開集合の補集合が閉集合であることを用いる",
      "generateFrom_iUnion": "各座標の生成族を合わせる",
      "induced_generateFrom_eq": "開集合の逆像から誘導位相を生成する",
      "TopologicalSpace.generateFrom_setOfPred_isOpen": "位相をその開集合全体から生成する",
      "Set.finite_range": "有限型の像が有限であることを用いる",
      "Set.mem_image": "像の元であることを定義に従って展開する",
      "mem_sInter": "共通部分の元であることを定義に従って展開する",
      "mem_sUnion": "族の和集合の元であることを定義に従って展開する",
      "mem_preimage": "逆像の元であることを定義に従って展開する"
    },
    "aliases": {
      "Eq.symm": [
        "等式の対称性"
      ],
      "Eq.trans": [
        "等式の推移性"
      ],
      "And.intro": [
        "連言導入"
      ],
      "And.left": [
        "連言の左消去"
      ],
      "And.right": [
        "連言の右消去"
      ],
      "Eq.mp": [
        "等式による移送"
      ],
      "IsCompact.image": [
        "コンパクト集合の連続像"
      ],
      "Continuous.comp": [
        "連続写像の合成"
      ],
      "le_trans": [
        "順序の推移性"
      ],
      "Subgroup.mul_mem": [
        "部分群の積に関する閉性"
      ],
      "Submodule.add_mem": [
        "部分加群の加法に関する閉性"
      ],
      "map_add": [
        "線形写像の加法性"
      ]
    }
  }
];

// Bundled community samples; original contributor wording is preserved.
export const COMMUNITY_PACKS = [
  {
    "id": "fr",
    "label": "Français",
    "words": {
      "assume": "Supposons {name}",
      "introduce": "Soit {name}",
      "witness": "Choisissons {name} de type",
      "let": "Posons {name}",
      "apply": "Appliquer {name}",
      "obtain": " pour obtenir",
      "use": "Utiliser {name}",
      "opaque": "Conserver le terme non développé",
      "function": "la fonction affichée",
      "edit": "Modifier cette inférence",
      "hidden": "étapes masquées",
      "limited": " (extraction limitée)"
    },
    "grammar": {
      "prefix": [
        "par",
        "appliquer"
      ],
      "using": [
        "avec"
      ],
      "join": [
        "et"
      ],
      "establish": [
        "Établir"
      ],
      "conclude": [
        "Conclure"
      ],
      "automatic": [
        "automatique"
      ]
    },
    "schema": 1,
    "rules": {
      "Eq.symm": "Par symétrie de l’égalité",
      "Eq.trans": "Par transitivité de l’égalité"
    },
    "aliases": {
      "Eq.symm": [
        "symétrie de l’égalité"
      ],
      "Eq.trans": [
        "transitivité de l’égalité"
      ]
    }
  },
  {
    "id": "ur",
    "label": "اردو",
    "words": {
      "assume": "فرض کریں {name}",
      "introduce": "{name} کو متعارف کروائیں",
      "witness": "گواہ {name} منتخب کریں، جس کی قسم",
      "let": "{name} کو مقامی طور پر متعین کریں",
      "apply": "{name} کا اطلاق کریں",
      "obtain": "، جس سے نتیجہ حاصل ہوتا ہے",
      "use": "{name} استعمال کریں",
      "opaque": "غیر منکشف رسمی اصطلاح برقرار رکھیں",
      "function": "ظاہر کردہ دالہ",
      "edit": "اس استدلال میں ترمیم کریں",
      "hidden": "پوشیدہ مراحل",
      "limited": " (استخراج محدود ہے)"
    },
    "grammar": {
      "prefix": [
        "بذریعہ",
        "لاگو کرکے"
      ],
      "using": [
        "کے ساتھ"
      ],
      "join": [
        "اور"
      ],
      "establish": [
        "متعارف کروائیں"
      ],
      "conclude": [
        "نتیجہ اخذ کریں"
      ],
      "automatic": [
        "خودکار تلاش"
      ]
    },
    "schema": 1,
    "rules": {
      "Eq.symm": "مساوات کی تقارن کی خاصیت سے",
      "Eq.trans": "مساوات کی تعدی کی خاصیت سے",
      "And.intro": "دونوں قضیوں کو ملا کر ان کا منطقی عطف قائم کریں",
      "And.left": "منطقی عطف کے پہلے جزو سے",
      "And.right": "منطقی عطف کے دوسرے جزو سے"
    },
    "aliases": {
      "Eq.symm": [
        "مساوات کی تقارن کی خاصیت"
      ],
      "Eq.trans": [
        "مساوات کی تعدی کی خاصیت"
      ],
      "And.intro": [
        "دو قضیوں کا منطقی عطف قائم کرنا"
      ],
      "And.left": [
        "منطقی عطف سے پہلا جزو اخذ کرنا"
      ],
      "And.right": [
        "منطقی عطف سے دوسرا جزو اخذ کرنا"
      ]
    }
  }
];
