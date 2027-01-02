<p align="center"><img src="web/logo.svg" width="64" alt="LeanDuet"></p>
<h1 align="center">LeanDuet</h1>
<p align="center"><a href="https://github.com/Liangebra/leanduet/actions/workflows/ci.yml"><img alt="Tests" src="https://img.shields.io/github/actions/workflow/status/Liangebra/leanduet/ci.yml?branch=main&style=flat-square"></a> <a href="LICENSE"><img alt="MIT" src="https://img.shields.io/badge/license-MIT-blue?style=flat-square"></a></p>
<p align="center"><a href="README.md">English</a> · <a href="README.zh-CN.md">简体中文</a> · <a href="README.ja.md">日本語</a></p>

<p align="center">面向 Lean 的双向数学语言编译器与证明编辑器。</p>
<p align="center"><a href="https://liangebra.github.io/leanduet/">在线体验</a> · <a href="https://github.com/Liangebra/leanduet/releases/tag/v0.1.0-alpha.1">下载</a> · <a href="docs/RESEARCH.md">研究文档</a> · <a href="https://liangebra.github.io/leanduet/community.html#zh">参与社区</a> · <a href="https://github.com/Liangebra/leanduet/discussions">讨论</a></p>

从源码打开可信项目 · `python cli.py open PATH` · [CLI / npm / PyPI](https://github.com/Liangebra/leanduet/blob/main/docs/PACKAGES.md) · [Workspace](https://github.com/Liangebra/leanduet/blob/main/docs/FILE_WORKSPACE.md)

---

[研究预览版 v0.1.0-alpha.1](https://github.com/Liangebra/leanduet/releases/tag/v0.1.0-alpha.1) · [便携 ZIP](https://github.com/Liangebra/leanduet/releases/download/v0.1.0-alpha.1/leanduet-v0.1.0-alpha.1.zip) · [SHA-256 校验](https://github.com/Liangebra/leanduet/releases/download/v0.1.0-alpha.1/leanduet-v0.1.0-alpha.1.sha256) · [安装与 Docker](docs/DISTRIBUTION.md)

校验并解压后，Windows 运行 `start.bat`，macOS 或 Linux 运行 `sh start.sh`，再打开 http://127.0.0.1:8765。验证证明需要安装 Lean。自动翻译结果仍需人工审阅。

[单独下载 Orbit 129 实验包](https://github.com/Liangebra/leanduet/releases/download/v0.1.0-alpha.1/LeanDuet_Orbit129_main_66ce066.zip)，内含四份证明的原生证据、依赖记录和复现脚本。

### 两分钟体验数学证明

打开[在线编辑器](https://liangebra.github.io/leanduet/)，展开资源管理器，选择 **体验引导证明**。修改一个中文分类讨论证明，使用确定性转译生成 Lean 候选并审阅。在线版不执行 Lean，真实验证需要本地服务。拓扑与黎曼猜想阅读案例、复现方法见[研究预览指南](docs/RESEARCH_PREVIEW.md)（英文）。

### 安装

需要 Python 3.10+。如需验证证明，请通过 elan 安装 [Lean 4](https://lean-lang.org/install/)。

```sh
git clone https://github.com/Liangebra/leanduet.git
cd leanduet
python server.py
```

打开 [localhost:8765](http://127.0.0.1:8765)。基础编辑器无需 Node.js、数据库或 AI 密钥。

如需使用已有 Lean 或 Mathlib 工程，先构建依赖，再运行：

```sh
python server.py --project /path/to/project
```

在线版是静态演示。工作台中的“Open Lean project folder”仅在浏览器本地索引项目源码，不会上传或运行 Lean。若要按需提取导入定理的实际证明项，请用 `python server.py --project /项目路径` 启动本地后端，并在浏览器打开同一目录。详见[项目阅读器边界](docs/PROJECT_READER.md)。

### 工作台

- 在左侧创建或打开 Markdown + LaTeX 数学文档，可切换源码、源码与预览并排、阅读视图；点击公式可直接修改其 LaTeX 源。可展开“证明结构候选”面板，查看带原文定位的论述线索与公式候选，但它们尚未形式化或经 Lean 验证。无法渲染的公式仍保留原文；确定性转译目前限于受控片段；另有可选 AI 候选生成原型，带原文定位但不代表语义忠实度已验证。
- 打开已有 Lean 项目目录，搜索文件、读取 Lake 元数据、浏览定理与定义并跳转 import。本地后端可按需构建所选模块及其依赖，读取已导入定理的真实 elaborated proof term，并列出传递公理；中文阅读目前是受限的类型驱动叙述，尚未达到教材式证明质量，也没有 tactic 到段落的源码对齐。
- 并排阅读受支持的数学证明和 Lean 源码，或切换为 Notebook 布局。
- 查看 elaboration 后的证明项、局部假设及其类型。
- 按需通过本地 Lean 捕获 tactic 的源码范围、前后目标和记录到的引用；这是 elaboration 观察，不代表作者的完整推理路线，见 [trace schema](docs/INFOTREE_TRACE.md)。
- 选中推理步骤，检索可用引理，审查并应用经过验证的局部修改。
- 使用受控数学语言组合推理，由 Lean 推断中间命题。
- 同时编辑存在命题的见证和依赖证明。
- 在普通推理行之间编写多个显式析取的嵌套双分支证明；分支假设留在局部作用域，只有共同结论返回上层。
- 合取与等价目标可用受限的子目标块分别证明各部分或两个方向；存在目标可指定一个已有且类型明确的局部见证，其性质仍作为子目标；未完成的证明洞仍标记为开放义务。
- 对“取满足某条件的元素”这类受限表达，若目标与已知类型的上下文同时支持全称引入和存在见证提取，系统会保留两种操作候选；集合限制会分别保留为成员义务或见证事实，并要求显式元素类型，已知集合载体可排除不匹配的类型标注。后续语义不足以区分时由用户选择，不猜测局部定义或子类型转换。
- 本地保存，导出 Lean 文件或工作区；数学叙事支持中、英、日三语。

- 在自由探索区书写猜想、反例与未完成的思路，不必遵循形式语法；按需选取公式进入类型检查。

LeanDuet 希望通过共享的类型化数学表示，在传统数学证明语言与 Lean 之间进行双向转译。核心编译机制不依赖大语言模型；AI 仅为可选扩展。目前仅实现有限数学结构的转换，尚不能完整转译任意教材证明。

[整体架构与研究方向](docs/ARCHITECTURE.md) · [核心研究任务](https://github.com/Liangebra/leanduet/issues/127)

### 为什么做 LeanDuet？

Lean 验证的是证明项，而非数学叙述。LeanDuet 尝试把数学叙述变成证明结构的可编辑视图，在保证正确性的同时保留作者选择的推理路径。类型推断、引理检索和结构检查由 Lean 完成，AI 不是验证器。

参见 [研究文档](docs/RESEARCH.md)、[TMN](lean/TMN.lean) 与[依赖上下文](lean/Dependent.lean)。

### 当前状态

项目仍处于研究原型阶段。项目阅读器本身只做源码索引；本地后端可对选中定理试验性提取 elaborated proof term，但尚未实现大型证明的教材式中文叙述及细粒度源码对应。自由中文到 Lean 转换、任意归纳类型分情况证明、完整项目级 LSP、宇宙多态导出和源码保留式语义编辑尚未完成。本地服务不是沙箱，只运行可信 Lean 代码。AI 和 Informath 为可选功能，参见[配置](docs/CONFIGURATION.md)。

### 参与贡献

欢迎提供数学证明案例、概念词汇、形式模型、测试或编辑器改进。

[贡献指南](CONTRIBUTING.md) · [新手任务](https://github.com/Liangebra/leanduet/issues?q=is%3Aissue+is%3Aopen+label%3A%22good+first+issue%22) · [路线图](docs/ROADMAP.md)

MIT · 独立项目，非 Lean 或 Mathlib 官方产品。

### 本地 Lean 与 Markdown 文件

用 `python server.py --workspace /path/to/proofs` 启动，在左侧**本地文件**中连接目录。
可以按相对路径打开、新建和保存两种文件。同名对应文件可并排查看和切换编辑，批量转换
会导出保留目录结构的 ZIP 和转换报告。在 Codex Cloud 中，挂载路径指向云工作区。
详见[文件工作区说明](docs/FILE_WORKSPACE.md)。

### 从中文推理段落修改 Lean

在本地工作台导入定理，选择中文并提取证明项。编辑目标推理，打开“阅读与编辑推理段落”。上方句子用于阅读，下方引用和局部实参可以修改。检查后先核对导出预览，再决定是否应用。导出会将 tactic 证明整理成项式证明，请保存原稿。

例如在两个前提 h、k 都证明 P ∧ Q 时，可将第一步“由 合取右消去 使用 h”改为“由 合取右消去 使用 k”，让第二步继续使用 h。输入“取 h 的一项”可通过概念检查查看候选。文档公式支持显式术语，如 `$《集合》 X$`，需要当前环境提供对应声明。详见[用例和验证范围](integrations/paragraphs/README.md)。
