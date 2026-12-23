module
public import SuccessiveRootsStageExact
public import Mathlib.Algebra.Colimit.DirectLimit

@[expose] public section
universe u v w

namespace InvariantsUniversality.SuccessiveRoots
open scoped Classical BigOperators
open InvariantsUniversality.LevelDivision InvariantsUniversality.Coordinates
noncomputable section

def stageLinear (S : Type u) [AddCommGroup S] (n m : ℕ) (h : n ≤ m) :
    Stage S →ₗ[ℤ] Stage S := (stageMap S n m h).toIntLinearMap

instance stageSystem (S : Type u) [AddCommGroup S] :
    DirectedSystem (fun _ : ℕ => Stage S) (fun n m h => stageLinear S n m h) where
  map_self := fun {i} x => stageMap_self i x
  map_map := fun {_ _ _} hij hjk x => stageMap_comp hij hjk x

abbrev H (S : Type u) [AddCommGroup S] :=
  DirectLimit (fun _ : ℕ => Stage S) (stageLinear S)

def fromStage (S : Type u) [AddCommGroup S] (n : ℕ) : Stage S →+ H S :=
  (DirectLimit.Module.of ℤ ℕ (fun _ => Stage S) (stageLinear S) n).toAddMonoidHom

theorem fromStage_injective (S : Type u) [AddCommGroup S] (n : ℕ) :
    Function.Injective (fromStage S n) :=
  DirectLimit.mk_injective (stageLinear S) (fun i j _ => advanceSteps_injective S i (j-i)) n

theorem fromStage_later {S : Type u} [AddCommGroup S] {a b : ℕ} (h : a ≤ b) (x : Stage S) :
    fromStage S b (stageMap S a b h x) = fromStage S a x :=
  DirectLimit.Module.of_f

theorem fromStage_exists {S : Type u} [AddCommGroup S] (x : H S) :
    ∃ n z, x = fromStage S n z :=
  DirectLimit.exists_eq_mk _ x

def baseEmbed (S : Type u) [AddCommGroup S] : S →+ H S :=
  (fromStage S 0).comp (baseIn S)

theorem baseEmbed_injective (S : Type u) [AddCommGroup S] : Function.Injective (baseEmbed S) :=
  (fromStage_injective S 0).comp (fun _ _ e => congrArg Prod.fst e)

theorem baseEmbed_stage {S : Type u} [AddCommGroup S] (n : ℕ) (s : S) :
    fromStage S n (baseIn S s) = baseEmbed S s := by
  rw [← stageMap_base (Nat.zero_le n) s, fromStage_later]
  rfl

def rootLetter (S : Type u) [AddCommGroup S] (n : ℕ) (y : Labels S) : H S :=
  fromStage S n (freeOne S y)

theorem rootLetter_transition {S : Type u} [AddCommGroup S] (n : ℕ) (y : Labels S) :
    rootLetter S n y = baseEmbed S (y.1 n) + (n+2) • rootLetter S (n+1) y := by
  unfold rootLetter
  rw [← fromStage_later (Nat.le_succ n) (freeOne S y), stageMap_next, nextStage_freeOne,
    map_add,map_nsmul,baseEmbed_stage]

theorem stageCompatible_after_steps {S D : Type*} [AddCommGroup S] [AddCommGroup D]
    (f : ℕ → Stage S →+ D) (h : ∀ n x, f (n+1) (nextStage S n x) = f n x)
    (n k : ℕ) (x : Stage S) :
    f (n+k) (advanceSteps S n k x) = f n x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [advanceSteps,AddMonoidHom.comp_apply, ← Nat.add_assoc,h,ih]

def gluingHom {S D : Type*} [AddCommGroup S] [AddCommGroup D]
    (f : ℕ → Stage S →+ D) (h : ∀ n x, f (n+1) (nextStage S n x) = f n x) : H S →+ D :=
  (DirectLimit.Module.lift ℤ ℕ (fun _ => Stage S) (stageLinear S) (fun n => (f n).toIntLinearMap)
    (fun i j hij x => by
      have e := stageCompatible_after_steps f h i (j-i) x
      rw [Nat.add_sub_of_le hij] at e
      exact e)).toAddMonoidHom

theorem gluingHom_stage {S D : Type*} [AddCommGroup S] [AddCommGroup D]
    (f : ℕ → Stage S →+ D) (h : ∀ n x, f (n+1) (nextStage S n x) = f n x)
    (n : ℕ) (x : Stage S) :
    gluingHom f h (fromStage S n x) = f n x := rfl

end
end InvariantsUniversality.SuccessiveRoots
#print axioms InvariantsUniversality.SuccessiveRoots.baseEmbed_injective
#print axioms InvariantsUniversality.SuccessiveRoots.rootLetter_transition
