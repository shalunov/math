import DetectedPatterns1639
import ReadSections1639
import AllTables1639

/-! Exact last row for the actual Add completion over the preparation.
The witness to failure of the class-two law may have a new carrier,
a new product and a new equation code. Both minima are attained. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open IU1631
open scoped commutatorElement
namespace IU1639.NamedGroup
universe u
variable {κ d q : Cardinal.{u}} {p : AddFull κ} {V : ℕ → AddFull κ} {t : Bool}

theorem positive_difference {B : Type u} [CompleteBooleanAlgebra B] {x y : B}
    (h : ¬x ≤ y) : ⊥ < x ⊓ yᶜ := by
  apply bot_lt_iff_ne_bot.mpr
  exact fun e => h ((le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr e)).trans_eq
    (compl_compl _))

theorem small_family_two (hr : κ.IsRegular) (hu : ℵ₀ < κ) (h : HypothesisA κ)
    (hd : ℵ₀ ≤ d) (hdκ : d < κ) (hlarge : Order.succ κ < 2 ^ d)
    (L : IntervalLadderSystem κ d) (hf : Family t p κ V q) (hq : q < 2 ^ d)
    (K : Fiber κ (AddFull κ)) (hkp : K.p ≤ p) (hm : K.p ≤ modelTest V K.A) :
    K.p ≤ modelTest (twoCode _) K.A := by
  have hk := hr.1
  have hκ : κ < 2 ^ d := (Order.lt_succ κ).trans hlarge
  have hθ := hk.trans (Order.le_succ κ)
  let : Nontrivial (AddFull κ) := add_nontrivial (Order.succ κ)
  have hsize : #(AddFull κ) ≤ Order.succ κ :=
    ((((exactTransfer _ hθ).1 (AddFull κ)).2.2 (add_density hθ)).2
      (add_ccc _) (successor_power hk h.1)).size
  have ht := hk.trans hκ.le
  have hsmall : q * #(AddFull κ) * Order.succ κ < 2 ^ d :=
    mul_lt_of_lt ht (mul_lt_of_lt ht hq (hsize.trans_lt hlarge)) hlarge
  have hs (s) (hsp : s ≤ K.p) : SectionModels s V K.congruence :=
    fun e v => (inf_le_inf_right _ hsp).trans (K.models hm e v)
  have repeated (x y : K.Point) : K.p ≤ K.congruence.eq ⁅⁅x,y⁆,y⁆ 1 := by
    by_contra hn
    have hpos := positive_difference hn
    obtain ⟨I,Y,inst,hI,hY,hd'⟩ := compress hk h hpos
      (hf.restrict (inf_le_left.trans hkp))
    have he := detected_repeated hr hu hd hdκ hκ L hY hd' (hs _ inf_le_left) x y
      (by rw [inf_assoc,compl_inf_eq_bot,inf_bot_eq])
    exact (hI.trans_lt hsmall).not_ge he
  apply force_two
  intro x y z
  by_contra hn
  have hpos := positive_difference hn
  obtain ⟨I,Y,inst,hI,hY,hd'⟩ := compress hk h hpos
    (hf.restrict (inf_le_left.trans hkp))
  have he := detected_exceptional hr hu hd hdκ hκ L hY hd' (hs _ inf_le_left)
    (fun a b => inf_le_left.trans (repeated a b)) x y z
    (by rw [inf_assoc,compl_inf_eq_bot,inf_bot_eq])
  exact (hI.trans_lt hsmall).not_ge he

theorem named_last_lower (hr : κ.IsRegular) (hu : ℵ₀ < κ) (h : HypothesisA κ)
    (hd : ℵ₀ ≤ d) (hdκ : d < κ) (hlarge : Order.succ κ < 2 ^ d)
    (L : IntervalLadderSystem κ d) (hn : ⊥ < p ⊓ failsTwo κ V)
    (hf : Family t p κ V q) : 2 ^ d ≤ q := by
  by_contra! hq
  apply hn.not_ge
  unfold failsTwo
  rw [inf_iSup_eq]
  apply iSup_le
  intro A
  let s := p ⊓ (modelTest V A ⊓ (modelTest (twoCode _) A)ᶜ)
  have hm : s ≤ modelTest V A := inf_le_right.trans inf_le_left
  let K : Fiber κ (AddFull κ) := ⟨A,s,hm.trans inf_le_left,slot_nonempty hr.1⟩
  have he : s ≤ modelTest (twoCode _) A :=
    small_family_two hr hu h hd hdκ hlarge L hf hq K inf_le_left hm
  exact (le_inf he (inf_le_right.trans inf_le_right)).trans_eq inf_compl_eq_bot

theorem exact_last (ch : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ₁)
    (hp : (2 : Cardinal.{u}) ^ ℵ₁ = ℵ_ 4)
    (hq : (2 : Cardinal.{u}) ^ (ℵ_ 2) = ℵ_ 4)
    (h : HypothesisA (ℵ_ 2 : Cardinal.{u}))
    (L : IntervalLadderSystem (ℵ_ 2 : Cardinal.{u}) ℵ₁)
    {p : AddFull (ℵ_ 2 : Cardinal.{u})} {R : ℕ → AddFull (ℵ_ 2 : Cardinal.{u})}
    (hn : ⊥ < p ⊓ failsTwo (ℵ_ 2 : Cardinal.{u}) R) (t : Bool) :
    IsLeast {q : Cardinal.{u} | Family t p (ℵ_ 2) R q} (ℵ_ 4) ∧
      number t p (ℵ_ 2 : Cardinal.{u}) R = ℵ_ 4 := by
  suffices hl : IsLeast {q : Cardinal.{u} | Family t p (ℵ_ 2) R q} (ℵ_ 4) from
    ⟨hl,hl.csInf_eq⟩
  have hu : ∀ (s : AddFull (ℵ_ 2 : Cardinal.{u})) (V : ℕ → AddFull (ℵ_ 2 : Cardinal.{u})),
      Family true s (ℵ_ 2 : Cardinal.{u}) V (ℵ_ 4) := by
    unfold AddFull
    rw [succ_two]
    exact cohen_upper ch hp hq
  obtain ⟨J,H,hJ,hg,hi,hc⟩ := hu p R
  refine ⟨⟨J,H,hJ,hg,fun _ => hi rfl,hc⟩,?_⟩
  have hl : Order.succ (ℵ_ 2 : Cardinal.{u}) < 2 ^ ℵ₁ := by
    rw [succ_two,hp]
    exact (Order.lt_succ _).trans_eq succ_three
  exact fun _ hf => hp.ge.trans (named_last_lower second_regular
    (aleph0_lt_aleph_one.trans first_lt_second) h aleph0_lt_aleph_one.le
    first_lt_second hl L hn hf)

end IU1639.NamedGroup
