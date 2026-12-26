import MBV.Singular
import MBV.Miss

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

variable {S : Set (Index κ)} {d : ∀ i, Factor (A.ν i)}
    {gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a}

/-- The product in Lemma 17.2.2, restricted to the bad coordinates
below the singular. Each tuple member loses a coordinate outright,
even after arbitrary local refinement. -/
def Diagonal (a : GroundScale κ θ) (s : Set (Index κ)) (P : Type u) [Preorder P]
    (ρ : Cardinal.{u}) : Prop :=
  let I := {i // i ∈ s ∧ succ (a.ν i) < ρ}
  let V (i : I) := DeltaCount.Stage (succ (a.ν i.val))
  let Tuple := ∀ i, BooleanSimpleGraph (PosetRO P) (V i)
  ∀ J : Type u, #J ≤ ρ → ∀ H : J → Tuple, ∃ G : Tuple, ∀ j, ∃ i,
    ∀ (p : P) (f : V i → V i → PosetRO P), ¬MapAt (condition p) (G i) (H j i) f

theorem Mixed.diagonal (h : Mixed A S gch d) (hκ : κ.IsSingular)
    {ρ : Cardinal.{u}} (bad : BadCofinal A S ρ) :
    Diagonal A S (ProductOrder d) ρ := by
  classical
  let I := {i // i ∈ S ∧ succ (A.ν i) < ρ}
  intro J hJ H
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 (hJ.trans_eq (mk_ord_toType ρ).symm)
  let τ (i : I) := succ (A.ν i.val)
  let prev (i : I) := {j : J // (e j).toOrd.val < (τ i).ord}
  have hs (i : I) : #(prev i) < succ (τ i) := by
    let f (j : prev i) : (τ i).ord.ToType :=
      Ordinal.ToType.mk ⟨(e j.val).toOrd.val,j.property⟩
    have inj : Function.Injective f := by
      intro j k he
      have h0 := (Ordinal.ToType.mk (o := (τ i).ord)).injective he
      have h1 := congrArg Subtype.val h0
      exact Subtype.ext (e.injective (Ordinal.ToType.mk.symm.injective (Subtype.ext h1)))
    exact (mk_le_of_injective inj).trans_lt ((mk_ord_toType _).trans_lt (lt_succ _))
  choose G hG using fun i : I =>
    missed (J := prev i) (fun p hcov => h.negative hκ i.val i.property.1 (hs i) p
      ((cover_iff_matrix (ordLabel_inj _)).mpr hcov)) (fun j => H j.val i)
  refine ⟨G,?_⟩
  intro j
  obtain ⟨k,hk,hlt,hr⟩ := bad _ (lt_ord.1 (e j).toOrd.property)
  let i : I := ⟨k,hk,hr⟩
  exact ⟨i,hG i ⟨j,lt_ord.2 hlt⟩⟩

#print axioms Mixed.diagonal
end MixedBV
