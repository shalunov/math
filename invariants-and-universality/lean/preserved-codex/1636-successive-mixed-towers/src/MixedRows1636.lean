import MixedMinimum1636
import IU1636TernaryTensor

/-! Simultaneous consequences on the original Boolean algebra.
Factorization by one real operation for each arity is separate from
the existence of a Borel chart for the resulting algebra. -/
noncomputable section
namespace IU.Model1636.Mixed
open Steps Cardinal Order IU1631 IU1632 IU1633 IU1633.Names IU1645 Hosts
open EastonGround DeltaCount EastonBV EastonBV.Name
variable {A : Type} [CompleteBooleanAlgebra A] {L : Hosts.Ladder} {W : Name A}

def Alternatives (P : Problem A) (H : T → P.Host) : Prop :=
  ∀ p : A, ⊥ < p →
    (P.value p = ↑(1 : Cardinal.{0}) ∧ P.Cover (1 : Cardinal).ord p ∧
      ∃ z : T, ∀ i : T, z < i → UniversalAt P p (H i)) ∨
    (P.value p = ↑theta ∧ P.Cover theta.ord p ∧
      ∀ τ : Ordinal.{0}, τ < theta.ord → ¬ P.Cover τ p)

def Chain (A I : Type) [CompleteBooleanAlgebra A] (H : T → TensorName A I lam) : Prop :=
  (∀ i, (H i).Laws ⊤) ∧ (∀ i j, i < j → (H i).embeds (H j) ⊤) ∧
    Absorbs (tensors A I lam lam) H ∧
    (∀ p : A, (tensors A I lam lam).Cover theta.ord p) ∧
    Alternatives (tensors A I lam lam) H

def GroupChain (A : Type) [CompleteBooleanAlgebra A] (law : Law)
    (H : T → GroupName A lam) : Prop :=
  (∀ i, law.holds ⊤ (H i)) ∧ (∀ i j, i < j → ∃ f, (H i).embedsBy (H j) ⊤ f) ∧
    Absorbs (groups A lam lam law true) H ∧
    (∀ p : A, (groups A lam lam law true).Cover theta.ord p ∧
      (groups A lam lam law false).Cover theta.ord p) ∧
    Alternatives (groups A lam lam law true) H

theorem chains {I : Type} [Finite I] [Nonempty I] (h : IU1635.Hyp lam theta nu)
    (hs : #A ≤ theta) : ∃ H, Chain A I H := by
  obtain ⟨H,hh,he,ht⟩ := tensor_chain (I := I) h hs
  have a := tensor_absorbs hh ht
  exact ⟨H,hh,he,a,a.upper,fun _ hp => a.minimum hp⟩

theorem group_chains (h : IU1635.Hyp lam theta nu) (hs : #A ≤ theta) (law : Law) :
    ∃ H, GroupChain A law H := by
  obtain ⟨H,hh,he,ht⟩ := group_chain h hs law
  have a := group_absorbs hh ht
  refine ⟨H,hh,he,a,fun p => ⟨a.upper p,?_⟩,fun _ hp => a.minimum hp⟩
  obtain ⟨K,hk,hf⟩ := a.upper p
  refine ⟨K,fun i => ?_,hf⟩
  exact (show law.holds p (K i) from hk i).1

structure Rows (L : Hosts.Ladder) (W : Name A) : Prop where
  retained : Hosts.Ternary.Model L W
  tensors : ∀ (I : Type) [Finite I] [Nonempty I], ∃ H, Chain A I H
  groups : ∀ law, ∃ H, GroupChain A law H
  factor : ∃ r : Labels → RealName A, Hosts.Tables W r ∧ ∀ n : ℕ,
    ∃ F : Hosts.Operation A (Fin (n+1)), ∃ H, Chain A (Fin (n+1)) H ∧
      (∀ i, Hosts.Factor F r ⊤ (H i).typed (H i).op) ∧
      ∀ m, ∃ K : Name A, sub K (space A (Fin (n+1))) = ⊤ ∧
        Borel (test (I := Fin (n+1)) K) ∧ (∀ x, test K x = F.run x m) ∧
        universalTruth (X := fun _ => Labels) (fun i (x : Fin (n+1) → Labels) => x i) K = ⊤

theorem rows (h : IU1635.Hyp lam theta nu) (hs : #A ≤ theta)
    (ht : Hosts.Ternary.Model L W) : Rows L W := by
  obtain ⟨r,hr⟩ := ht.previous.previous.tables
  refine ⟨ht,fun _ _ _ => chains h hs,group_chains h hs,r,hr,fun n => ?_⟩
  obtain ⟨F,hb,hf,_⟩ := hr.finite n
  obtain ⟨H,hh⟩ := chains (I := Fin (n+1)) h hs
  exact ⟨F,H,hh,fun i => hf ⊤ (H i) (hh.1 i),hb⟩

end IU.Model1636.Mixed
