import Cohen1634
import BorelDefs1634

/-! Countable supports for arbitrary bits of names in Add(ω,κ).
The target is locally independent of every Boolean value on a support
which omits its coordinate. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.Borel
open Cardinal IU1631 IU1637Cohen EastonGround Set Order
universe u v

abbrev Coord (κ : Cardinal.{u}) := Color κ × Color (ℵ₀ : Cardinal.{u})
abbrev RO (κ : Cardinal.{u}) := PosetRO (Add κ)

variable {κ : Cardinal.{u}}

theorem support_bit (a : RO κ) :
    ∃ S : Set (Coord κ), S.Countable ∧ Supported S a := by
  classical
  let D (p : Add κ) := condition p ≤ a ∨ condition p ≤ aᶜ
  have hd : SparseNames.DenseBelow D := by
    intro p
    by_cases h : ∃ q ≤ p, condition q ≤ a
    · obtain ⟨q,hq,he⟩ := h
      exact ⟨q,hq,Or.inl he⟩
    · refine ⟨p,le_rfl,Or.inr ((condition_le_iff _ _).2 ((lower_mem_hnot _ _).2 ?_))⟩
      intro q hq hqa
      exact h ⟨q,hq,(condition_le_iff _ _).2 hqa⟩
  obtain ⟨A,hA,ha,hit⟩ := SparseNames.exists_deciding_antichain D hd
  have : Countable A := mk_le_aleph0_iff.mp (lt_succ_iff.mp (add_ccc κ _ ha))
  let S := ⋃ q : A, dom q.val
  have hS : S.Countable := countable_iUnion fun q =>
    le_aleph0_iff_set_countable.mp q.val.small.le
  have kept (d : Add κ) (h : d ∈ A) : Retains S d := subset_iUnion (fun q : A => dom q.val) ⟨d,h⟩
  refine ⟨S,hS,?_⟩
  intro p hp
  apply (condition_le_iff _ _).2
  apply (regularize_roSet _ _).1
  intro q hq
  obtain ⟨d,hd',s,hsq,hsd⟩ := hit q
  have hsp : project S s ≤ project S p := (project_le_iff _ _).2 (hsq.trans hq)
  obtain ⟨t,htp,hts,_⟩ := lift_refinement le_rfl p _ hsp
  have htd : t ≤ d := hts.trans ((project_le_iff s ⟨d,kept d hd'⟩).2 hsd)
  rcases hA d hd' with he | he
  · exact ⟨s,hsq,(condition_le_iff _ _).1 ((condition_mono hsd).trans he)⟩
  · have hb := le_inf ((condition_mono htp).trans hp) ((condition_mono htd).trans he)
    rw [inf_compl_eq_bot] at hb
    exact (positive t (bot_unique hb)).elim

theorem support_family {I : Type v} [Countable I] (f : I → RO κ) :
    ∃ S : Set (Coord κ), S.Countable ∧ ∀ i, Supported S (f i) := by
  choose S hS hs using (fun i => support_bit (f i))
  exact ⟨⋃ i, S i, countable_iUnion hS,fun i => (hs i).mono (subset_iUnion S i)⟩

theorem support_sup {S : Set (Coord κ)} {a b : RO κ}
    (ha : Supported S a) (hb : Supported S b) : Supported S (a ⊔ b) := by
  have h := Supported.compl le_rfl ((Supported.compl le_rfl ha).inf (Supported.compl le_rfl hb))
  rwa [compl_inf,compl_compl,compl_compl] at h

theorem support_infimum {I : Type v} {S : Set (Coord κ)} {f : I → RO κ}
    (h : ∀ i, Supported S (f i)) : Supported S (⨅ i, f i) := by
  have hs := Supported.compl le_rfl
    (Supported.iSup le_rfl (fun i => Supported.compl le_rfl (h i)))
  simpa only [compl_iSup,compl_compl] using hs

theorem support_implies {S : Set (Coord κ)} {a b : RO κ}
    (ha : Supported S a) (hb : Supported S b) : Supported S (a ⇨ b) := by
  rw [himp_eq]
  exact support_sup hb (Supported.compl le_rfl ha)

/-- Stronger than merely saying that the omitted bit itself is unsupported. -/
theorem no_local_read {S : Set (Coord κ)} {a : RO κ} (ha : Supported S a)
    (p : Add κ) (x : Coord κ) (hx : x ∉ S) (hf : x ∉ dom p)
    (h : condition p ≤ same a (bit ℵ₀ x)) : False := by
  let q := put le_rfl p x hf true
  have hq : condition q ≤ a :=
    (le_inf (condition_mono (put_le le_rfl p x hf true)) (bit_true (put_bit _ _ _ _ _))).trans
      (le_himp_iff.mp (h.trans inf_le_right))
  have he : restrict S q = restrict S p :=
    congrArg Subtype.val (project_put le_rfl p x hf hx true)
  have hs := ha q hq
  rw [he] at hs
  have hp := (condition_mono (weaken S p)).trans hs
  have ht := (le_inf le_rfl hp).trans (le_himp_iff.mp (h.trans inf_le_left))
  exact hf (mem_dom.mpr ⟨true,(bit_true_iff le_rfl p x).mp ht⟩)

end IU1634.Borel
