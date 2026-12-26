import MBV.Sheets
import MBV.Bank

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
universe u

namespace MixedBV
open Set Cardinal Ordinal Order EastonGround SparseSpectrum

namespace Sheets
variable {P : Type u} [Preorder P]
local notation "B" => PosetRO P

/-- A table on the whole roster with a simultaneous agreement partition
on the prescribed level. Only the bank for that level is counted. -/
private theorem level_table (hp : Nonempty P) {X : Type u} (A : Set X)
    {s : Cardinal.{u}} (hb : Bank P (#A) s) :
    ∃ T : DeltaCount.Stage s → X → B, ∀ f : X → B, ∃ D : DeltaCount.Stage s → B,
      (⨆ i, D i) = ⊤ ∧ (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧
      ∀ i y, y ∈ A → D i ⊓ f y = D i ⊓ T i y := by
  classical
  obtain ⟨U,hU,hread⟩ := hb
  obtain ⟨_,_,g,hg,_⟩ := hread (fun _ => ⊥) (Classical.choice hp)
  have : Nonempty U := ⟨⟨g,hg⟩⟩
  obtain ⟨e⟩ := (Cardinal.le_def U (DeltaCount.Stage s)).1 (hU.trans_eq (mk_ord_toType _).symm)
  obtain ⟨z⟩ := Cardinal.eq.1 (show #(DeltaCount.Stage (#A)) = #A from mk_ord_toType _)
  let T (i : DeltaCount.Stage s) (y : X) : B :=
    if h : y ∈ A then (Function.invFun e i).val (z.symm ⟨y,h⟩) else ⊥
  refine ⟨T,?_⟩
  intro f
  let C (i : DeltaCount.Stage s) : B :=
    ⨅ y : A, (f y.val ⇨ T i y.val) ⊓ (T i y.val ⇨ f y.val)
  have hc : (⨆ i, C i) = ⊤ := by
    apply top_unique
    apply le_of_positive_dense
    intro p _
    obtain ⟨q,hq,b,hb',he⟩ := hread (fun j => f (z j).val) p
    let a : U := ⟨b,hb'⟩
    refine ⟨q,hq,(condition_le_iff _ _).1 (le_iSup_of_le (e a) ?_)⟩
    apply le_iInf
    intro y
    have hm : condition q ⊓ f y.val = condition q ⊓ T (e a) y.val := by
      unfold T
      rw [dite_eq_left y.property,Function.leftInverse_invFun e.injective a]
      simpa only [Equiv.apply_symm_apply] using he (z.symm y)
    exact le_inf (le_himp_iff.2 (hm.le.trans inf_le_right))
      (le_himp_iff.2 (hm.ge.trans inf_le_right))
  obtain ⟨D,hd,hle,hdis⟩ := arbitrary_cover_partition C hc
  refine ⟨D,hd,hdis,?_⟩
  intro i y hy
  have h := (hle i).trans (iInf_le _ (⟨y,hy⟩ : A))
  exact le_antisymm (le_inf inf_le_left (le_himp_iff.1 (h.trans inf_le_left)))
    (le_inf inf_le_left (le_himp_iff.1 (h.trans inf_le_right)))

private theorem sum_bound {X Y : Type u} {F : X → Type u} {k : Cardinal.{u}}
    (hk : ℵ₀ ≤ k) (hx : #X ≤ k) (hy : #Y ≤ k) (hf : ∀ x, #(F x) ≤ k) :
    #(Σ x, Y × F x) ≤ k := by
  have he : k * k = k := (mul_eq_max hk hk).trans (max_self k)
  have h (x : X) : #(Y × F x) ≤ k := by
    rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    exact (mul_le_mul' hy (hf x)).trans_eq he
  rw [mk_sigma]
  exact (Cardinal.sum_le_mk_mul_iSup _).trans ((mul_le_mul' hx (ciSup_le' h)).trans_eq he)

end Sheets

/-- Sheets for any prescribed ground rank. At a fixed level the sizes
of all earlier banks have a common bound strictly below the singular. -/
theorem sheets_exist {P : Type u} [Preorder P] (hp : Nonempty P) {r : Cardinal.{u}}
    (hr : r.IsSingular) (hb : ∀ k < r, Bank P k (succ (succ (max ℵ₀ k))))
    (m : Levels r) : Nonempty (Sheets P m) := by
  classical
  let V := DeltaCount.Stage r
  let I := Index r
  let A (i : I) : Set V := {x | m.rank x ≤ i}
  let s (i : I) := succ (succ (max ℵ₀ (#(A i))))
  let code (i : I) := DeltaCount.Stage (s i)
  have hV : #V = r := mk_ord_toType _
  have hI : #I < r := (mk_ord_toType _).trans_lt hr.cof_ord_lt
  have hω : ℵ₀ < r := hr.aleph0_le.lt_of_ne (fun e => not_isSingular_aleph0 (e.symm ▸ hr))
  have hs (i : I) : s i < r :=
    hr.isSuccLimit.succ_lt (hr.isSuccLimit.succ_lt (max_lt_iff.2 ⟨hω,m.small i⟩))
  have hcode (i : I) : #(code i) = s i := mk_ord_toType _
  have hm {i j : I} (h : i ≤ j) : s i ≤ s j :=
    succ_mono (succ_mono (max_le_max le_rfl (mk_le_mk_of_subset
      (show A i ⊆ A j from fun _ hx => le_trans hx h))))
  choose T ht using fun i : I => Sheets.level_table hp (A i) (hb _ (m.small i))
  refine ⟨⟨code,T,ht,?_,?_⟩⟩
  · intro i
    let k := max #I (s i)
    have hmax : max ℵ₀ (#(A i)) ≤ k :=
      ((le_succ _).trans (le_succ _)).trans (le_max_right _ _)
    refine lt_of_le_of_lt ?_ (show k < r from max_lt_iff.2 ⟨hI,hs i⟩)
    refine Sheets.sum_bound ((le_max_left _ _).trans hmax)
      ((le_max_right _ _).trans hmax) (le_max_left _ _) ?_
    intro x
    exact (hcode _).trans_le ((hm x.property).trans (le_max_right _ _))
  · apply le_antisymm
    · exact Sheets.sum_bound hr.aleph0_le hV.le hI.le
        (fun _ => (hcode _).trans_le (hs _).le)
    have ne (i : I) : Nonempty (code i) :=
      mk_ne_zero_iff.1 ((hcode i).trans_ne (succ_ne_zero _))
    let f (x : V) : Σ y : V, I × code (m.rank y) :=
      ⟨x,m.rank x,Classical.choice (ne (m.rank x))⟩
    have inj : Function.Injective f := fun _ _ e => congrArg Sigma.fst e
    exact hV.symm.trans_le (mk_le_of_injective inj)

#print axioms sheets_exist
end MixedBV
end
