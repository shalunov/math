from pathlib import Path
import re
mods=Path('modules.txt').read_text().split()
assert sorted(mods)==sorted(p.stem for p in Path().glob('IU631*.lean'))
defs=[]
thms=[]
for m in mods:
    stack=[]
    for line in Path(m+'.lean').read_text().splitlines():
        if line.startswith('namespace '): stack.append(line.split()[1])
        if line.startswith('end '): assert stack.pop()==line.split()[1]
        if line.startswith('theorem '): thms.append('.'.join(stack+[line.split()[1]]))
        if line.startswith(('def ','structure ','abbrev ')): defs.append('.'.join(stack+[line.split()[1]]))
    assert not stack
assert len(set(thms))==len(thms)
print('import IU631Products')
print('set_option pp.universes true')
print('set_option pp.proofs false')
print('''open IU631 IU823
example : ∀ (L : U) (Z : TransitiveZF L), AD L →
    ∀ (κ : Ordinal.{0}) (h : κ.toZFSet ∈ L), InitialIn Z h →
    ∀ n : ℕ, 3 ≤ n → ∀ b : Tag κ → ℕ, Case Z h n b →
      ((∃ w, Witness (X Z h) n (graph (X Z h)) w) ↔ ∃ f, Criterion Z h n b f) ∧
      ((∃ f, Criterion Z h n b f) → ∃ g, Witness (X Z h) n (bag (X Z h)) g) :=
  IU631.printed_products_6_3_1''')
for n in ['IU631.ProductsSpec','IU631.Witness','IU631.Criterion','IU631.Case','IU631.Intervals','IU631.CofinalOmega','IU631.InitialIn','IU631.H','IU631.Good','IU631.Full','IU631.MapOn','IU631.X','IU631.Q','IU631.C','IU631.graph','IU631.bag','IU631.Ternary','IU823.AD','IU823.TransitiveZF','IU631Final.Positive','IU631Final.Sections','IU631Final.Palette.Win','IU631Final.Palette.query','IU631Final.Hom']:
    print('#print',n)
deps=['IU631FO.products_necessity_6_3_1','IU631.positiveTransfer','IU631.omegaCriterion','IU633FO.printed_rectangles_6_3_3','IU633FO.any_partition','IU633FO.chanAD','InvariantsUniversality.Chapter6.InternalJ.fixedJ','InvariantsUniversality.Chapter6.InternalJ.row_swap']
for n in deps+thms+defs:
    print('#check @'+n)
    print('#print axioms',n)
