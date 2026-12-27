import IU4102InfiniteUpper
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


/-- The actual interval enumeration, retained as a single graph for
all comparisons at successors and limits. -/
structure FreeOrder (u v d f : V) : Prop where
  dom : graph f (el d) (fun r => r ∈ v ∧ r ∉ u)
  onto : ∀ r, r ∈ v → r ∉ u → ∃ b, val f b r
  mono : ∀ b c r s, val f b r → val f c s → (b ∈ c ↔ r ∈ s)

theorem FreeOrder.index (H : ZF V) {u v d f b i : V}
    (p : FreeOrder u v d f) (ov : ord v) (od : ord d) (bi : val f b i) :
    tail u i b := restrictTail H ov od p.dom p.onto p.mono bi

theorem FreeOrder.entry (H : ZF V) {u v d f b i : V}
    (p : FreeOrder u v d f) (ov : ord v) (od : ord d) (iv : i ∈ v)
    (ui : u ∈ i) (tb : tail u i b) : val f b i := by
  obtain ⟨c,ci⟩ := p.onto i iv (fun iu => noSelfMem H i ((ordMember ov iv).1 u ui i iu))
  exact (tailUnique H (p.index H ov od ci) tb) ▸ ci

theorem FreeOrder.above (H : ZF V) {u v d f b i : V}
    (p : FreeOrder u v d f) (ov : ord v) (od : ord d) (uv : u ∈ v)
    (bi : val f b i) (pb : ¬ void b) : u ∈ i := by
  obtain ⟨iv,nu⟩ := (typed p.dom bi).2
  rcases compareOrd H (ordMember ov uv) (ordMember ov iv) with (ui|rfl)|iu
  · exact ui
  · exact (pb (reverseTail (fun _ h => h) (p.index H ov od bi))).elim
  · exact (nu iu).elim

theorem FreeOrder.zero (H : ZF V) {u v d f z : V}
    (p : FreeOrder u v d f) (ov : ord v) (od : ord d)
    (uv : u ∈ v) (zz : void z) : val f z u := by
  obtain ⟨b,bu⟩ := p.onto u uv (noSelfMem H u)
  have e := emptyEq H (reverseTail (fun _ h => h) (p.index H ov od bu)) zz
  exact e ▸ bu

theorem FreeOrder.next (H : ZF V) {u v d f b c i : V}
    (p : FreeOrder u v d f) (ov : ord v) (od : ord d)
    (uv : u ∈ v) (bi : val f b i) (cb : succ c b) : ∃ j, succ j i ∧ val f c j := by
  have iv := (typed p.dom bi).2.1
  have oi := ordMember ov iv
  have ui := p.above H ov od uv bi (fun z => z c (succMem cb))
  obtain ⟨j,ji,tj,uj⟩ := removeLastRank H oi ui cb (p.index H ov od bi)
  refine ⟨j,ji,?_⟩
  rcases uj with uj|rfl
  · exact p.entry H ov od (ov.1 i iv j (succMem ji)) uj tj
  · exact p.zero H ov od uv (reverseTail (fun _ h => h) tj)

theorem FreeOrder.last (H : ZF V) {u v d f c j : V}
    (p : FreeOrder u v d f) (ov : ord v) (od : ord d) (uv : u ∈ v)
    (cd : succ c d) (jv : succ j v) : val f c j := by
  obtain ⟨r,rv,tc,ur⟩ := removeLastRank H ov uv cd
    (show tail u v d from ⟨od,f,p.dom,p.onto,p.mono⟩)
  have eq := succUniq H rv jv
  subst r
  rcases ur with uj|rfl
  · exact p.entry H ov od (succMem jv) uj tc
  · exact p.zero H ov od uv (reverseTail (fun _ h => h) tc)

theorem FreeOrder.limit (H : ZF V) {u v d f b i : V}
    (p : FreeOrder u v d f) (ov : ord v) (od : ord d) (uv : u ∈ v)
    (bi : val f b i) (lb : lim b) : lim i :=
  offsetLimit H (ordMember ov (typed p.dom bi).2.1) (p.above H ov od uv bi lb.1)
    (p.index H ov od bi) lb

end IU4102.Native
