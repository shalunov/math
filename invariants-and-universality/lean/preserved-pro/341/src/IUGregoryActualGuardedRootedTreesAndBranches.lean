import IUGregoryOriginalBaireStock
import Mathlib.Order.WellFounded
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Induction
import Mathlib.Topology.Clopen

namespace InvariantsUniversality.OpenJoining1042.GuardedTrees
open Set
open scoped Classical

abbrev Address := List ℕ

def TreeStep (S : Set Address) (u w : Address) : Prop :=
  ∃ i : ℕ, u = w ++ [i] ∧ u ∈ S

theorem step_child {S : Set Address} (w : Address) (i : ℕ)
    (hi : w ++ [i] ∈ S) : TreeStep S (w ++ [i]) w := ⟨i, rfl, hi⟩

structure RootedTree where
  carrier : Set Address
  root : [] ∈ carrier
  parent : ∀ w i, w ++ [i] ∈ carrier → w ∈ carrier

def RootedTree.Valid (S : RootedTree) : Prop := Acc (TreeStep S.carrier) []

theorem accessible_live (S : RootedTree) (hS : S.Valid) (w : Address)
    (hw : w ∈ S.carrier) : Acc (TreeStep S.carrier) w := by
  induction w using List.reverseRecOn with
  | nil => exact hS
  | append_singleton w i ih =>
    exact (ih (S.parent w i hw)).inv (step_child w i hw)

end InvariantsUniversality.OpenJoining1042.GuardedTrees

namespace InvariantsUniversality.OpenJoining1042.RawGuard
open Set Function Topology TopologicalSpace
open scoped Classical Topology
open InvariantsUniversality.OpenJoining1042.GuardedTrees

def finitePrefix (x : Baire) (n : ℕ) : Address :=
  List.ofFn fun i : Fin n => x i

theorem prefix_succ (x : Baire) (n : ℕ) :
    finitePrefix x (n+1) = finitePrefix x n ++ [x n] := by
  simpa only [finitePrefix,List.concat_eq_append,Fin.val_castSucc,Fin.val_last] using
    (List.ofFn_succ' (fun i : Fin (n+1) => x i.val))

def Branch (T : RootedTree) (z : Baire) : Prop :=
  ∀ n, finitePrefix z n ∈ T.carrier

theorem valid_iff_noBranch (T : RootedTree) : T.Valid ↔ ¬ ∃ z, Branch T z := by
  constructor
  · intro h
    rintro ⟨z,hz⟩
    apply (not_acc_iff_exists_descending_chain.mpr ⟨finitePrefix z,rfl,?_⟩) h
    exact fun n => ⟨z n,prefix_succ z n,hz (n+1)⟩
  · intro hn
    by_contra hbad
    obtain ⟨w,h0,hw⟩ := not_acc_iff_exists_descending_chain.mp hbad
    choose j hj using hw
    have he (n : ℕ) : w n = finitePrefix j n := by
      induction n with
      | zero => exact h0
      | succ n ih => rw [(hj n).1,ih,prefix_succ]
    refine hn ⟨j,fun n => ?_⟩
    cases n with
    | zero => exact T.root
    | succ n => exact he (n+1) ▸ (hj n).2

theorem select_clopen {X A : Type*} [TopologicalSpace X] (f : X → A)
    (hf : ∀ a, IsClopen {x | f x = a}) (U : A → Set X)
    (hU : ∀ a, IsClopen (U a)) : IsClopen {x | x ∈ U (f x)} := by
  have open_select (P : A → Set X) (hP : ∀ a, IsOpen (P a)) :
      IsOpen {x | x ∈ P (f x)} := by
    rw [show {x | x ∈ P (f x)} = ⋃ a, {x | f x = a} ∩ P a by
      ext x
      simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff]
      exact ⟨fun h => ⟨f x,rfl,h⟩,fun ⟨a,h,hm⟩ => h.symm ▸ hm⟩]
    exact isOpen_iUnion fun a => (hf a).isOpen.inter (hP a)
  exact ⟨isOpen_compl_iff.mp (open_select (fun a => (U a)ᶜ) (fun a => (hU a).isClosed.isOpen_compl)),
    open_select U fun a => (hU a).isOpen⟩

end InvariantsUniversality.OpenJoining1042.RawGuard
