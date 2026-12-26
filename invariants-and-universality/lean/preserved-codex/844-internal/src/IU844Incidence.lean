import IU844History

/-! Local agreement of continuous reads and the cost of a horizontal
section contained in one cylinder. -/

namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c q τ A g h n m k i j r s t u v a b coin : M}
set_option maxHeartbeats 18500000
set_option maxRecDepth 5120

def Agreement (w A g a v i n : M) : Prop :=
  ∀ t x, t ∈ᵐ A → App g t x → PrefixEq a t i →
    ∀ j, j ∈ᵐ w → (j ∈ᵐ n ∨ j = n) → ∀ y, App v j y ↔ App x j y

def Over (v h n : M) : Prop := ∃ x y, App v n x ∧ App h n y ∧ y ∈ᵐ x

/-- The tree report at depth n+1 is read on a branch neighborhood. -/
def Stable (c : M) (R : M → M → M → Prop) (n v r j : M) : Prop :=
  ∀ s, s ∈ᵐ c → PrefixEq r s j → R n v s

theorem Agreement.of_continuous (cont : ContinuousRead w A g)
    (hw : Omega w) (ha : a ∈ᵐ A) (hv : App g a v) (hn : n ∈ᵐ w) :
    ∃ i, i ∈ᵐ w ∧ Agreement w A g a v i n := by
  obtain ⟨l,sl,hl⟩ := hw.1.2 n hn
  obtain ⟨j,hj,eq⟩ := cont a v l ha hv hl
  exact ⟨j,hj,fun t x ht hx e k _ le => eq t x ht hx e k ((sl k).2 le)⟩

theorem FO.agreement (w A g : M) {α : Type} {x y z v : (α → M) → M}
    (hx : TermD x) (hy : TermD y) (hz : TermD z) (hv : TermD v) :
    PredD (fun b => Agreement w A g (x b) (y b) (z b) (v b)) := by
  unfold Agreement
  repeat' first | apply FO.pref | in_step

theorem Fair.point (hf : Fair w c coin) (zf : ZF M) (hw : Omega w) : InhabitedSet c := by
  obtain ⟨⟨_,_,m⟩,o,app,one⟩ := hf.1
  obtain ⟨r,hr⟩ := zf.one_member hw one
  by_contra no
  exact m.2.2.2.1 c o (fun x hx => no ⟨x,hx⟩) app r hr

theorem Fair.cylinderBudget (hf : Fair w c coin) (zf : ZF M) (hw : Omega w)
    {U : M} (op : OpenSquare w c U) (hk : k ∈ᵐ w)
    (bound : ∀ r s t, r ∈ᵐ c → s ∈ᵐ c → t ∈ᵐ c → App U r t → App U s t →
      PrefixEq r s k) : Level w c coin k U := by
  refine ⟨op,?_⟩
  intro t ht
  obtain ⟨H,hH⟩ := zf.sep (fun r => App U r t) c (by inside)
  have center : ∃ r, r ∈ᵐ c ∧ ∀ s, s ∈ᵐ H → PrefixEq r s k := by
    by_cases h : InhabitedSet H
    · obtain ⟨r,hr⟩ := h
      obtain ⟨rc,rt⟩ := (hH r).1 hr
      exact ⟨r,rc,fun s hs => bound r s t rc ((hH s).1 hs).1 ht rt ((hH s).1 hs).2⟩
    · obtain ⟨r,hr⟩ := hf.point zf hw
      exact ⟨r,hr,fun s hs => False.elim (h ⟨s,hs⟩)⟩
  obtain ⟨r,hr,rad⟩ := center
  obtain ⟨B,d,hB,app,dy⟩ := hf.2 k r hk hr
  obtain ⟨E,hE,law⟩ := hf.1.1
  obtain ⟨a,ha⟩ := law.2.1.total (hE.2.1 H (op.open_horizontal ht hH))
  exact ⟨H,a,d,hH,ha,dy,law.mono zf hw
    (fun s hs => (hB s).2 ⟨((hH s).1 hs).1,rad s hs⟩) ha app⟩

end IU844
