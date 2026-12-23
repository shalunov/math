module

public import MarkedSuffix

@[expose] public section

open Set Function Filter Topology TopologicalSpace
open scoped Topology

namespace InvariantsUniversality.MarkedSuffix
open JPCube

/-- A finite bay of simultaneous tests may share precisely the tails
indexed by a common state. All tests and the old boxes are satisfied
by one finite clopen certificate. -/
def bankReadIndex {A K : Type*} {n : ℕ} (w : Fin n ↪ A) (k : K) (j : ℕ) : A ⊕ (K × ℕ) :=
  if h : j < n then Sum.inl (w ⟨j,h⟩) else Sum.inr (k,j-n)

set_option linter.unnecessarySimpa false in
theorem bankReadIndex_injective {A K : Type*} {n : ℕ} (w : Fin n ↪ A) (k : K) :
    Injective (bankReadIndex w k) := by
  intro i j he
  apply readIndex_injective w
  have H := congrArg (Sum.map id Prod.snd) he
  by_cases hi : i < n <;> by_cases hj : j < n <;> simpa [bankReadIndex,readIndex,hi,hj] using H

def bankRead {A K : Type*} {n : ℕ} (w : Fin n ↪ A) (k : K)
    (x : A ⊕ (K × ℕ) → Cantor) : ℕ → Cantor :=
  x ∘ bankReadIndex w k

theorem continuous_bankRead {A K : Type*} {n : ℕ} (w : Fin n ↪ A) (k : K) :
    Continuous (bankRead w k) :=
  continuous_pi fun i => continuous_apply (bankReadIndex w k i)

theorem isOpenMap_bankRead {A K : Type*} {n : ℕ} (w : Fin n ↪ A) (k : K) :
    IsOpenMap (bankRead w k) := isOpenMap_precompose (bankReadIndex_injective w k)

theorem finite_bank_suffix {A K L : Type*} [Countable A] [Countable K] [Finite L]
    {n : ℕ} (w : L → Fin n ↪ A) (key : L → K) (U : L → Set (ℕ → Cantor))
    (ho : ∀ l, IsOpen (U l)) (hd : ∀ l, Dense (U l))
    {O : Set (A ⊕ (K × ℕ) → Cantor)} (hO : IsOpen O) (hOn : O.Nonempty) :
    ∃ x : A ⊕ (K × ℕ) → Cantor, Injective x ∧ ∃ F : Finset (A ⊕ (K × ℕ)), ∃ N : ℕ,
      ∀ y, (∀ j ∈ F, y j ∈ PiNat.cylinder (x j) N) →
        y ∈ O ∧ ∀ l, bankRead (w l) (key l) y ∈ U l := by
  classical
  let V := ⋂ l, bankRead (w l) (key l) ⁻¹' U l
  have hVopen : IsOpen V := isOpen_iInter_of_finite fun l => (ho l).preimage (continuous_bankRead _ _)
  have hVdense : Dense V := by
    let _ : PolishSpace (A ⊕ (K × ℕ) → Cantor) := PolishSpace.mk
    exact dense_iInter_of_isOpen (fun l => (ho l).preimage (continuous_bankRead _ _))
      (fun l => (hd l).preimage (isOpenMap_bankRead _ _))
  obtain ⟨x,hxV,hxO⟩ := hVdense.exists_mem_open hO hOn
  obtain ⟨z,hzi,hzO,hzV⟩ := dense_injective_array.exists_mem_open (hO.inter hVopen)
    (⟨x,hxO,hxV⟩ : (O ∩ V).Nonempty)
  obtain ⟨F,B,hB,hsub⟩ := isOpen_pi_iff.mp (hO.inter hVopen) z ⟨hzO,hzV⟩
  have hloc (j) (hj : j ∈ F) := JPCube.exists_prefix (hB j hj).1 (hB j hj).2 0
  let k : A ⊕ (K × ℕ) → ℕ := fun j => if hj : j ∈ F then (hloc j hj).choose else 0
  let N := F.sup k
  refine ⟨z,hzi,F,N,fun y hy => ?_⟩
  have hyB : y ∈ (F : Set (A ⊕ (K × ℕ))).pi B := by
    intro j hj
    have he : k j ≤ N := Finset.le_sup hj
    apply (hloc j hj).choose_spec.2
    apply PiNat.mem_cylinder_iff.mpr
    intro i hi
    have hj' : j ∈ F := hj
    have hlt : i < k j := by simpa only [k,dite_eq_left hj'] using hi
    exact PiNat.mem_cylinder_iff.mp (hy j hj) i (hlt.trans_le he)
  have hyOV := hsub hyB
  exact ⟨hyOV.1,fun l => mem_iInter.mp hyOV.2 l⟩

end InvariantsUniversality.MarkedSuffix
