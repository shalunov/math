import IU13BNativeNumericNORInclusion

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000

namespace IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B.ModelBT.Wadge
open IU13B.ModelBT.Wadge.Projective
variable {M : ZFCModel.{0}}

def nrNat (M : ZFCModel.{0}) : Nat → M.obj
  | 0 => M.empty
  | n+1 => M.succ (nrNat M n)

theorem nrNat_mem (M : ZFCModel.{0}) (n : Nat) : M.mem (nrNat M n) M.omega := by
  induction n with
  | zero => exact M.laws.infinity.1.1
  | succ n ih => exact M.laws.infinity.1.2 _ ih

theorem nrNat_eq_iff (M : ZFCModel.{0}) (n m : Nat) :
    nrNat M n = nrNat M m ↔ n = m := by
  refine ⟨?_,congrArg _⟩
  induction n generalizing m with
  | zero =>
    cases m
    · exact fun _ => rfl
    · exact fun h => (M.succ_ne _ h.symm).elim
  | succ n ih =>
    cases m with
    | zero => exact fun h => (M.succ_ne _ h).elim
    | succ m =>
      intro h
      exact congrArg Nat.succ (ih m (M.succ_inj (nrNat_mem M _) (nrNat_mem M _) h))

def NRRows (M : ZFCModel.{0}) (q S A I L K B D z x : M.obj) : Prop :=
  (∀ i, M.mem i M.omega → (NRRead M q S (nrNat M 0) i M.empty ↔ NRNode M A I i)) ∧
  (∀ i j, M.mem i M.omega → M.mem j M.omega →
    (NRRead M q S (nrNat M 1) i j ↔ NREdge M A I L i j)) ∧
  (∀ i j, M.mem i M.omega → M.mem j M.omega →
    (NRRead M q S (nrNat M 2) i j ↔ NRKey M A I K i j)) ∧
  (∀ i j, M.mem i M.omega → M.mem j M.omega →
    (NRRead M q S (nrNat M 3) i j ↔ M.atPair B i j)) ∧
  (∀ i j, M.mem i M.omega → M.mem j M.omega →
    (NRRead M q S (nrNat M 4) i j ↔ M.atPair D i j)) ∧
  (∀ i, M.mem i M.omega → (NRRead M q S (nrNat M 5) i M.empty ↔ i = z)) ∧
  (∀ i, M.mem i M.omega → (NRRead M q S (nrNat M 6) i M.empty ↔ M.atPair I x i))

theorem nr_rows {q S A I L K B D z x : M.obj} (h : NRBook M q S A I L K B D z x) :
    NRRows M q S A I L K B D z x := by
  have all (k i j) (in' : M.mem i M.omega) (jn : M.mem j M.omega) :=
    h.2 (nrNat M k) i j (nrNat_mem M k) in' jn
  have row (k i j) : NRField M A I L K B D z x (nrNat M k) i j ↔
    (k = 0 ∧ j = M.empty ∧ NRNode M A I i) ∨ (k = 1 ∧ NREdge M A I L i j) ∨
    (k = 2 ∧ NRKey M A I K i j) ∨ (k = 3 ∧ M.atPair B i j) ∨
    (k = 4 ∧ M.atPair D i j) ∨ (k = 5 ∧ i = z ∧ j = M.empty) ∨
    (k = 6 ∧ j = M.empty ∧ M.atPair I x i) := by
    change ((nrNat M k = nrNat M 0 ∧ j = M.empty ∧ NRNode M A I i) ∨
      (nrNat M k = nrNat M 1 ∧ NREdge M A I L i j) ∨
      (nrNat M k = nrNat M 2 ∧ NRKey M A I K i j) ∨
      (nrNat M k = nrNat M 3 ∧ M.atPair B i j) ∨
      (nrNat M k = nrNat M 4 ∧ M.atPair D i j) ∨
      (nrNat M k = nrNat M 5 ∧ i = z ∧ j = M.empty) ∨
      (nrNat M k = nrNat M 6 ∧ j = M.empty ∧ M.atPair I x i)) ↔ _
    simp only [nrNat_eq_iff]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    simpa [nrNat] using (all 0 _ _ hi (nrNat_mem M 0)).trans (row 0 i M.empty)
  · intro i j hi hj
    simpa [nrNat] using (all 1 _ _ hi hj).trans (row 1 i j)
  · intro i j hi hj
    simpa [nrNat] using (all 2 _ _ hi hj).trans (row 2 i j)
  · intro i j hi hj
    simpa [nrNat] using (all 3 _ _ hi hj).trans (row 3 i j)
  · intro i j hi hj
    simpa [nrNat] using (all 4 _ _ hi hj).trans (row 4 i j)
  · intro i hi
    simpa [nrNat] using (all 5 _ _ hi (nrNat_mem M 0)).trans (row 5 i M.empty)
  · intro i hi
    simpa [nrNat] using (all 6 _ _ hi (nrNat_mem M 0)).trans (row 6 i M.empty)

end IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate

