import SectionGuest1639

/-! Read the noncommutation bit at the host. The two labels are ordinal
names selected independently at each vertex. Every refinement uses
the same tests, so the public §16.3.8 obstruction applies. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups.Boundary IU1632 IU1638
namespace IU1639
universe u
variable {κ : Cardinal.{u}} {B G H : Type u} [CompleteBooleanAlgebra B] [Group G] [Group H]
  {p s : B} {V : ℕ → B} {D : EqValue B G} {T : EqValue B H}

theorem reflect_commute {f : G → H} (he : SectionEmbed s D T f) {q : B} (hq : q ≤ s)
    {x y : G} {X Y : H} (hx : q ≤ T.eq (f x) X) (hy : q ≤ T.eq (f y) Y) :
    q ⊓ D.eq (x*y) (y*x) = q ⊓ T.eq (X*Y) (Y*X) := by
  have hu := (he.1 (x*y) (y*x)).trans (T.change (he.2 x y) (he.2 y x))
  have hh := congrArg (fun d => q ⊓ d) hu
  simp only [← inf_assoc,inf_eq_left.mpr hq] at hh
  exact hh.trans (T.commute hx hy)

def sectionHost (T : EqValue B H) (L : Slot κ → H) : Named B 2 κ Bitslot.{u} :=
  fun t => binaryName (T.eq (L (t 0) * L (t 1)) (L (t 1) * L (t 0)))ᶜ

theorem section_reads (hk : ℵ₀ ≤ κ) (A : Named B 2 κ Bitslot.{u})
    (R C : Slot κ → G) (ha : ∀ v : Fin 2 → Slot κ,
      let d := D.eq (R (v 0) * C (v 1)) (C (v 1) * R (v 0))
      (A v).piece no ≤ d ∧ p ⊓ (A v).piece yes ⊓ d = ⊥)
    (L : Slot κ → H) (hL : ∀ y, p ≤ ⨆ k, T.eq y (L k))
    {f : G → H} (he : SectionEmbed s D T f) (hs : s ≤ p) :
    ∃ l : Labels B 2 κ κ, Reads s (sectionHost T L) A l := by
  let : Nonempty (Slot κ) := slot_nonempty hk
  choose u hu using fun y => Index.select _ (hL y)
  let l : Labels B 2 κ κ := twoRecord (fun i => u (f (R i))) (fun j => u (f (C j)))
  refine ⟨l,fun v t z q hq ht hz => ?_⟩
  have h₀ := (le_inf (hq.trans hs) (ht 0)).trans (hu (f (R (v 0))) (t 0))
  have h₁ := (le_inf (hq.trans hs) (ht 1)).trans (hu (f (C (v 1))) (t 1))
  have hh := reflect_commute he hq h₀ h₁
  rcases z with ⟨_|_⟩
  · change q ≤ (T.eq (L (t 0) * L (t 1)) (L (t 1) * L (t 0)))ᶜᶜ
    rw [compl_compl]
    exact ((le_inf le_rfl (hz.trans (ha v).1)).trans_eq hh).trans inf_le_right
  · apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff.mpr
    rw [← hh]
    exact bot_unique ((inf_le_inf_right _ (le_inf (hq.trans hs) hz)).trans_eq (ha v).2)

theorem section_budget (hk : ℵ₀ ≤ κ) (hm : SectionModels p V D)
    (a b : G) (hn : p ⊓ D.eq (a*b) (b*a) = ⊥) {J : Type u}
    (Y : J → Type u) [∀ j, Group (Y j)] (T : ∀ j, EqValue B (Y j))
    (hl : ∀ j, ∃ L : Slot κ → Y j, ∀ y, p ≤ ⨆ k, (T j).eq y (L k))
    (hc : SectionCover p κ V Y T) : Budget p 2 κ κ Bitslot.{u} (#J) := by
  choose L hL using hl
  refine ⟨J,le_rfl,fun j => sectionHost (T j) (L j),fun A q hq hqp => ?_⟩
  obtain ⟨S,hS,hM,R,C,ha⟩ := section_guest hk hm a b hn A
  obtain ⟨j,s,hs,hsq,f,hf⟩ := hc S hS _ hM q hq hqp
  obtain ⟨l,hr⟩ := section_reads hk A R C ha (L j) (hL j) hf (hsq.trans hqp)
  exact ⟨j,l,s,hs,hsq,hr⟩

theorem add_section_lower (hk : ℵ₀ < κ) (h : HypothesisA κ)
    {p : AddRO (Order.succ κ)} (hp : ⊥ < p)
    {V : ℕ → AddRO (Order.succ κ)} {D : EqValue (AddRO (Order.succ κ)) G}
    (hm : SectionModels p V D) (a b : G) (hn : p ⊓ D.eq (a*b) (b*a) = ⊥)
    {J : Type u} (Y : J → Type u) [∀ j, Group (Y j)]
    (T : ∀ j, EqValue (AddRO (Order.succ κ)) (Y j))
    (hl : ∀ j, ∃ L : Slot κ → Y j, ∀ y, p ≤ ⨆ k, (T j).eq y (L k))
    (hc : SectionCover p κ V Y T) : Order.succ κ ≤ #J := by
  have hu := ((add_square hk h).2.2 p hp).1
  rw [← U_bits_eq_WU (zeroSlot hk.le)] at hu
  exact hu.ge.trans (csInf_le' (section_budget hk.le hm a b hn Y T hl hc))
end IU1639
