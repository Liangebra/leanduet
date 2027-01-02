"""Run against a local server with GF installed and Playwright Chromium."""
import os
import sys
from playwright.sync_api import sync_playwright, expect

source = """theorem duet_and (P Q : Prop) (h k : P ∧ Q) : Q ∧ P := by
  exact And.intro (And.right h) (And.left h)
"""


def exercise(browser, width):
    page = browser.new_page(viewport=dict(width=width, height=844))
    errors = []
    page.on("pageerror", lambda e: errors.append(str(e)))
    page.goto(sys.argv[1])
    q = page.locator
    page.set_default_timeout(180000)
    page.on("dialog", lambda d: d.accept())
    q("#lean").fill(source)
    q("#adopt").click()
    q('[data-view="typed"]').click()
    q("#typedLanguage").select_option("zh")
    q("#extractTerm").click()
    expect(q("#typedStatus")).to_contain_text("Extracted from Lean", timeout=600000)
    q("#typedTree").evaluate("""t=>{
      const n=[...t.querySelectorAll('.typedNode')].find(n=>
        n.querySelector(':scope > summary')?.textContent.includes('And.intro'));
      if(!n)throw Error(t.innerText);
      for(let d=n;d&&d!==t;d=d.parentElement)if(d.tagName==='DETAILS')d.open=true;
      n.querySelector(':scope > .typedEdit').click();
    }""")
    q("#gfEnabled").check()
    q("#readParagraph").click()
    fields = q("#paragraph input")
    expect(fields).to_have_count(3, timeout=600000)
    assert fields.first.input_value() == "取 h 的右合取项"
    fields.first.fill("取 k 的右合取项")
    fields.nth(1).fill("由 h 可得其第一项。")
    q("#paragraph button").click()
    expect(q("#applyPatch")).to_be_enabled(timeout=600000)
    assert q("#lean").input_value() == source
    q("#applyPatch").click()
    assert "⟨k.right, h.left⟩" in q("#lean").input_value()
    assert not errors, errors
    print(width, q("#lean").input_value())
    page.close()


with sync_playwright() as p:
    chromium = p.chromium.launch(executable_path=os.getenv("CHROMIUM"))
    for size in (1440, 390):
        exercise(chromium, size)
    chromium.close()
