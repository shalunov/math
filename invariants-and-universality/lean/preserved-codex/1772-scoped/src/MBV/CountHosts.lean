import MBV.Spectrum
import MBV.GlobalCover

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
universe u

namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum

variable {κ θ : Cardinal.{u}} {A : GroundScale κ θ}

variable {P : Type u} [Preorder P] {r a : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage r
local notation "L" => (ordLabel (Cardinal.ord r))

def ExactHosts (P : Type u) [Preorder P] (k t : Cardinal.{u}) : Prop :=
  interpretedHostNumberOnCheckRoster (P := P) (ordLabel k.ord) = t ∧
  ∀ p : P, namedLocalHostNumber (ordLabel k.ord) p = t

theorem count_hosts (hp : Nonempty P)
    (up : ∃ J : Type u, #J ≤ a ∧ FixedBooleanCover (P := P) L J)
    (lo : ∀ (J : Type u) (_ : #J < a) (p : P), ¬BelowBooleanCover L J p) :
    ExactHosts P r a := by
  obtain ⟨J,hJ,cov⟩ := up
  constructor
  · let A := {k | ∃ M : Type u, #M = k ∧ FixedBooleanCover (P := P) L M}
    have h : #J ∈ A := ⟨J,rfl,cov⟩
    refine ((csInf_le' h).trans hJ).antisymm (le_csInf ⟨_,h⟩ ?_)
    rintro _ ⟨M,rfl,hh⟩
    exact le_of_not_gt fun h => lo M h (Classical.choice hp) (fixedBooleanCover_below _ _ hh)
  · intro p
    let A := {k | ∃ M : Type u, #M = k ∧ BelowBooleanCover (P := P) L M p}
    have h : #J ∈ A := ⟨J,rfl,fixedBooleanCover_below _ p cov⟩
    refine ((csInf_le' h).trans hJ).antisymm (le_csInf ⟨_,h⟩ ?_)
    rintro _ ⟨M,rfl,hh⟩
    exact le_of_not_gt (fun h => lo M h p hh)

theorem Bank.hosts (hr : ℵ₀ ≤ r) (h : Bank P r a) :
    ∃ J : Type u, #J ≤ a ∧ FixedBooleanCover (P := P) L J := by
  classical
  have he : #(V × V) = #V := by
    simp only [mk_prod,Cardinal.lift_id,show #V = r from mk_ord_toType _,mul_eq_max hr hr,max_self]
  obtain ⟨e⟩ := Cardinal.eq.1 he
  obtain ⟨T,ht,hcov⟩ := h
  let edge (t : T) (x y : V) := if x = y then (⊥ : B) else t.val (e (min x y,max x y))
  have symm (t : T) (x y : V) : edge t x y = edge t y x := by
    simp only [edge, min_comm y x, max_comm y x, eq_comm (a := y) (b := x)]
  let H (t : T) : BooleanSimpleGraph B V := ⟨edge t,symm t,fun x => ite_eq_left rfl⟩
  refine ⟨T,ht,H,?_⟩
  intro G p
  obtain ⟨q,hq,g,hg,heq⟩ := hcov (fun v => G.bit (e.symm v).1 (e.symm v).2) p
  let t : T := ⟨g,hg⟩
  have refl := localNamedEmbedding_check L (ordLabel_inj _) q (H t) (H t)
    (Function.Embedding.refl V) (fun _ _ => rfl)
  refine ⟨q,hq,t,_,refl.1,refl.2.1,?_⟩
  intro x y
  refine Eq.trans ?_ (refl.2.2 x y)
  change condition q ⊓ G.bit x y = condition q ⊓ edge t x y
  unfold edge
  split
  · next h =>
      subst y
      rw [G.loopless]
  · have hh := heq (e (min x y,max x y))
    rw [e.symm_apply_apply] at hh
    rcases le_total x y with h|h
    · rw [min_eq_left h,max_eq_right h] at hh ⊢
      exact hh
    · rw [min_eq_right h,max_eq_left h] at hh ⊢
      rw [G.symm]
      exact hh

theorem negative_exact {S : Set (Index κ)} {d : ∀ i, Factor (A.ν i)}
    {gch : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → (2 : Cardinal) ^ c = succ c}
    (h : Mixed A S gch d) (hκ : κ.IsSingular)
    (j : Index κ) (hj : j ∈ S) :
    ExactHosts (ProductOrder d) (succ (A.ν j)) (succ (succ (A.ν j))) := by
  apply count_hosts ⟨fun i => Classical.choice (d i).nonempty⟩
    ((selected_bank hκ d gch j le_rfl).hosts ((A.regular j).aleph0_le.trans (le_succ _)))
  intro J hJ p hcov
  exact h.negative hκ j hj hJ p hcov

#print axioms Bank.hosts
#print axioms negative_exact
end MixedBV
