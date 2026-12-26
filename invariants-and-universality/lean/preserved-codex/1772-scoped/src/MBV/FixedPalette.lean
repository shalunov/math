import MBV.FixedRows
import MBV.FixedSmall

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P V : Type u} [Preorder P] {ρ : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "K" => DeltaCount.Stage ρ

/-- Cardinal preservation separates two different possible degrees of
the very same receiving vertex, even on a proper Boolean piece. -/
theorem degree_separated (hp : RegularProtection P) (D : V → B)
    {b d : Cardinal.{u}} (hd : ℵ₀ ≤ d) (h : b < d) :
    Disjoint (degreeAt D b) (degreeAt D d) := by
  apply Disjoint.symm
  apply disjoint_iff_inf_le.2
  apply (show degreeAt D d ⊓ degreeAt D b ≤ lowerDegree D (DeltaCount.Stage d) ⊓
      upperDegree D (DeltaCount.Stage b) from inf_le_inf inf_le_left inf_le_right).trans
  unfold lowerDegree upperDegree
  rw [iSup_inf_eq]
  apply iSup_le
  intro a
  rw [inf_iSup_eq]
  apply iSup_le
  intro t
  obtain ⟨F,hF,hcover⟩ := degree_rows a t
  exact hcover.trans_eq (small_rows hp (hd.trans_eq (mk_ord_toType _).symm)
    ((mk_ord_toType _).trans_lt (h.trans_eq (mk_ord_toType _).symm)) F hF)

/-- A proposed root can expose only one degree per slot. The join over
possible neighbor images is taken before the guest is chosen. -/
theorem slot_single (hp : RegularProtection P) {b : K → Cardinal.{u}}
    (hi : ∀ k, ℵ₀ ≤ b k) (inj : Function.Injective b)
    (H : BooleanSimpleGraph B V) (v : V) (r : Index ρ)
    (k m : K) (ne : k ≠ m) : Disjoint (slotDegree b H v r k) (slotDegree b H v r m) := by
  apply disjoint_iff_inf_le.2
  unfold slotDegree
  rw [iSup_inf_eq]
  apply iSup_le
  intro z
  rw [inf_iSup_eq]
  apply iSup_le
  intro w
  rcases eq_or_ne z w with rfl|h
  · apply (inf_le_inf inf_le_right inf_le_right).trans
    rcases lt_or_gt_of_ne (inj.ne ne) with h|h
    · exact disjoint_iff_inf_le.1 (degree_separated hp _ (hi m) h)
    exact disjoint_iff_inf_le.1 (degree_separated hp _ (hi k) h).symm
  exact (inf_le_inf inf_le_left inf_le_left).trans (disjoint_iff_inf_le.1
    ((ports (H.bit v) (Index ρ)).single r z w h))

/-- At coordinate i choose a color outside the union of the palettes
of all roots in group i. The selected color is a name, so this one
sequence works against arbitrary lists in the regular-open algebra. -/
theorem omit_root_palettes {J : Type u} (hp : RegularProtection P) (hr : ρ.IsSingular)
    {b : K → Cardinal.{u}} (hi : ∀ k, ℵ₀ ≤ b k) (inj : Function.Injective b)
    (hJ : #J ≤ ρ) (H : J → BooleanSimpleGraph B K) :
    ∃ a : DegreeChoices P ρ, ∀ j v, ∃ i, ∀ r k,
      Disjoint (a.pick i k) (slotDegree b (H j) v r k) := by
  have size : #(J × K) ≤ ρ := by
    simp only [mk_prod,Cardinal.lift_id,show #K = ρ from mk_ord_toType _]
    exact (mul_le_mul' hJ (le_refl ρ)).trans_eq
      ((mul_eq_max hr.aleph0_le hr.aleph0_le).trans (max_self ρ))
  obtain ⟨group,thin,full⟩ := grouped_roots hr size
  let T (i : Index ρ) := group i × Index ρ
  have short (i : Index ρ) : #(T i) < #K := by
    let d := max #(group i) ρ.ord.cof
    have hδ : ℵ₀ ≤ ρ.ord.cof := Ordinal.aleph0_le_cof_iff.mpr
      (Ordinal.one_lt_cof_iff.mpr (Cardinal.isSuccLimit_ord hr.aleph0_le))
    have hd : ℵ₀ ≤ d := hδ.trans (le_max_right _ _)
    have ha : d < ρ := max_lt (thin i) hr.cof_ord_lt
    unfold T
    simp only [mk_prod,Cardinal.lift_id,show #(Index ρ) = ρ.ord.cof from mk_ord_toType _,
      show #K = ρ from mk_ord_toType _]
    exact (mul_le_mul' (show #(group i) ≤ d from le_max_left _ _)
      (show ρ.ord.cof ≤ d from le_max_right _ _)).trans_lt
      (((mul_eq_max hd hd).trans (max_self d)).trans_lt ha)
  let F (i : Index ρ) (t : T i) (k : K) :=
    slotDegree b (H t.1.val.1) t.1.val.2 t.2 k
  have all (i : Index ρ) : (⨆ k, (⨆ t, F i t k)ᶜ) = ⊤ := by
    have none := small_rows hp (hr.aleph0_le.trans_eq (mk_ord_toType _).symm) (short i)
      (F i) (fun t => slot_single hp hi inj _ _ _)
    rw [← compl_iInf,none,compl_bot]
  choose pick total sub single using fun i => arbitrary_cover_partition
    (fun k => (⨆ t, F i t k)ᶜ) (all i)
  refine ⟨⟨pick,total,single⟩,?_⟩
  intro j v
  obtain ⟨i,mem⟩ := full (j,v)
  refine ⟨i,?_⟩
  intro r k
  exact (le_compl_iff_disjoint_right.mp (sub i k)).mono_right
    (le_iSup (fun t => F i t k) (⟨(j,v),mem⟩,r))

#print axioms degree_separated
#print axioms slot_single
#print axioms omit_root_palettes
end MixedBV
end
