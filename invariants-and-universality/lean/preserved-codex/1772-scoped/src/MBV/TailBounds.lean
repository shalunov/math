import MBV.TailDiagonal
import MBV.TailSingleton

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {κ ρ k : Cardinal.{u}} {A : GroundScale κ 0} {S : Set (Index κ)}
    {d : ∀ i, Factor (A.ν i)}
    {gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a}

/-- Fill a bounded initial segment jointly using a single small bank.
The remaining selected successors are distinct entries of either tail. -/
theorem Mixed.tail_obstruction (h : Mixed A S gch d) (hκ : κ.IsSingular)
    (hr : ρ.IsSingular) (bad : BadCofinal A S ρ) (hk : k < ρ) (s : Bool)
    {J : Type u} (hJ : #J ≤ ρ) {c : PosetRO (ProductOrder d)} (hc : c ≠ ⊥) :
    ¬ TupleCover (ProductOrder d) J (@entry ρ k s) c := by
  intro cover
  let T := {i // i ∈ S ∧ succ (A.ν i) < ρ}
  let b (i : T) := succ (A.ν i.val)
  let E : Set T := {i | b i < k}
  let μ := max k κ.ord.cof
  obtain ⟨i,_,_,hρ⟩ := bad 0 (aleph0_pos.trans_le hr.aleph0_le)
  have hμ : μ < ρ := max_lt hk ((A.width i).trans ((lt_succ _).trans hρ))
  have hi : ℵ₀ ≤ μ := le_trans
    (Ordinal.aleph0_le_cof_iff.2 (Ordinal.one_lt_cof_iff.2 (isSuccLimit_ord hκ.aleph0_le)))
    (le_max_right _ _)
  have hE : #E ≤ μ := (mk_subtype_le _).trans ((mk_subtype_le _).trans
    ((mk_ord_toType _).trans_le (le_max_right _ _)))
  obtain ⟨K,hK,early⟩ := tuple_upper hi hE (fun j : E => b j.val)
    (fun j => le_trans (le_of_lt j.property) (le_max_left _ _)) (h.small_banks hκ μ)
  rw [max_eq_right hi] at hK
  have small : #K ≤ ρ := hK.trans (hr.isSuccLimit.succ_lt (hr.isSuccLimit.succ_lt hμ)).le
  choose f he using fun j : (Eᶜ : Set T) =>
    tail_hit (s := s) ((A.regular j.val.val).aleph0_le.trans (le_succ _))
      (le_of_not_gt (show ¬ b j.val < k from j.property)) j.val.property.2 (fun _ => ⟨_,rfl⟩)
  have inc : StrictMono (fun i => succ (A.ν i)) := by
    intro a z haz
    exact ((lt_succ _).trans (spacing_all_lt wellFounded_lt A.spacing haz)).trans (lt_succ _)
  have inj : Function.Injective f := by
    intro j l eq
    exact Subtype.ext (Subtype.ext (inc.injective
      ((he j).symm.trans ((congrArg entry eq).trans (he l)))))
  have late : TupleCover (ProductOrder d) J (fun j : (Eᶜ : Set T) => b j.val) c :=
    cover.pull f inj he
  have hsize : #(K × J) ≤ ρ := by
    simp only [mk_prod,Cardinal.lift_id]
    exact (mul_le_mul' small hJ).trans_eq
      ((mul_eq_max hr.aleph0_le hr.aleph0_le).trans (max_self _))
  exact (h.diagonal hκ bad).no_tuple hsize hc (TupleCover.splice b E early late)

/-- In the bounded branch every sufficiently late entry has an actual
universal ordinary graph name. One tuple works even at the limit entries. -/
theorem FullGraphs.tail_singleton (hg : FullGraphs A S d) (hn : ¬BadCofinal A S ρ) :
    ∃ t < ρ, ∀ k, t < k → ∀ s : Bool, ∀ c : PosetRO (ProductOrder d),
      TupleCover (ProductOrder d) PUnit.{u+1} (@entry ρ k s) c := by
  unfold BadCofinal at hn
  push Not at hn
  obtain ⟨t,ht,avoid⟩ := hn
  refine ⟨t,ht,?_⟩
  intro k hk s c
  apply singleton_tuple
  intro i
  refine (hg.2 (entry i) (aleph0_le_aleph _) ?_).2
  intro j hj e
  have hti : t < entry i := hk.trans_le i.property.1
  exact i.property.2.1.not_ge (le_trans (avoid j hj (hti.trans_eq e.symm)) e.le)

#print axioms Mixed.tail_obstruction
#print axioms FullGraphs.tail_singleton
end MixedBV
end
