import NamePower1636

/-! Exact external cardinalities of the names. Even though the
internal continuum is Λ, the full algebra and the set of names for
labels both have size θ in the ground. -/
noncomputable section
namespace IU.Model1636.Steps
open Cardinal EastonGround IU1631 IU1632 IU1645 DeltaCount Order Set
open IU1635
variable {A : Type} [CompleteBooleanAlgebra A]

theorem algebra_large [Nontrivial A] (gch : GroundGCH) (hp : FinalPower A nu theta) :
    theta ≤ #A := by
  by_contra! hlt
  have hle := lt_succ_iff.mp (hlt.trans_eq Mixed.successor.symm)
  have hm : lam ^ nu = lam := by
    have e := (gch nu isRegular_aleph_one.aleph0_le).trans succ_nu
    rw [← e,← power_mul,mul_eq_self isRegular_aleph_one.aleph0_le]
  have sz : #(Stage nu → A) ≤ lam := by
    rw [mk_arrow,lift_id,lift_id,mk_ord_toType]
    exact (power_le_power_right hle).trans_eq hm
  obtain ⟨f,hf⟩ := list_of_bound sz
  obtain ⟨g,hg⟩ := hp.2 lam lam_lt_theta f
  obtain ⟨i,rfl⟩ := hf g
  have htop : (⊤ : A) ≤ finalSameBits (f i) (f i) :=
    le_iInf fun _ => le_inf (le_himp_iff.mpr inf_le_right) (le_himp_iff.mpr inf_le_right)
  exact top_ne_bot (htop.trans_eq (hg i) |>.antisymm bot_le)

theorem bit_injection (A : Type) [CompleteBooleanAlgebra A] : #A ≤ #(Val A lam) := by
  let a := zeroColor uncountable_lam.le
  obtain ⟨b,hb⟩ := (Cardinal.noMaxOrder uncountable_lam.le).exists_gt a
  let x : Val A lam := Mixed.atom a
  let y : Val A lam := Mixed.atom b
  have hxy : x.agree y = ⊥ := TG.separated (e := Equiv.refl Labels) hb.ne
  let f (p : A) := Pad.cut p x y
  have mono {p q : A} (he : f p = f q) : p ≤ q := by
    have h₁ : p ≤ (f q).agree x := he ▸ (show p ≤ (f p).agree x from Pad.cut_on _ _ _)
    have h₂ : qᶜ ≤ (f q).agree y := Pad.cut_off _ _ _
    apply disjoint_compl_right_iff.mp
    exact disjoint_iff_inf_le.mpr ((Test.trans
      (inf_le_left.trans (h₁.trans_eq (Index.agree_symm _ _)))
      (inf_le_right.trans h₂)).trans_eq hxy)
  exact mk_le_of_injective (f := f) (fun _ _ he => (mono he).antisymm (mono he.symm))

theorem raw_sizes [Nontrivial A] (gch : GroundGCH) (hs : #A ≤ theta) (hp : FinalPower A nu theta) :
    #A = theta ∧ #(Val A lam) = theta ∧ ¬ #A ≤ lam ∧ ¬ #(Val A lam) = lam := by
  have h := algebra_large gch hp
  have h' := h.trans (bit_injection A)
  exact ⟨hs.antisymm h,(Mixed.point_bound (locked_hyp gch) hs).antisymm h',
    (lam_lt_theta.trans_le h).not_ge,(lam_lt_theta.trans_le h').ne'⟩

theorem ground_mismatch (gch : GroundGCH) :
    Cardinal.continuum ≠ lam ∧ ¬ Coexistence := by
  have h : Cardinal.continuum ≠ lam := (ground_continuum gch).trans_ne nu_lt_lam.ne
  exact ⟨h,fun t => h t.2.2.1⟩
end IU.Model1636.Steps
