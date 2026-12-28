import IU1077AllPowerStages
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

/-- Unconditional power schedule. The initial frame may already
carry an arbitrary finite set of seed elements. -/
def powerStep (e : ℕ → Seed) (i : ℕ) (W : Frame) : Frame :=
  let t := power_request W.attained (e i) (W.small e i)
  ⟨t.choose,t.choose_spec.1,W.pending e i,W.small e i⟩

variable (F : Frame) (e : ℕ → Seed)
def runs : ℕ → Frame
  | 0 => F
  | i+1 => powerStep e i (runs i)

abbrev row (i) := (runs F e i).lvl

theorem row_step (i) :
    (row F e i).N ≤ (row F e (i+1)).N ∧
    keeps (row F e i) (row F e (i+1)) ((runs F e i).pending e i) ∧
    IsOfFinOrder ((row F e (i+1)).π (e i)) ∧
    Taken (row F e i) (.inl (e i)) (row F e (i+1)) ∧ Listed (row F e (i+1)) ∧
    Kazhdan (row F e (i+1)).Q :=
  (power_request (runs F e i).attained (e i) ((runs F e i).small e i)).choose_spec.2

def powersTower : Tower Seed where
  N i := (row F e i).N
  normal i := (row F e i).normal
  mono := monotone_nat_of_le_succ (fun i => (row_step F e i).1)

theorem rows_grow : Monotone (fun i => (runs F e i).carry) :=
  monotone_nat_of_le_succ (fun _ _ w => Or.inl w)

theorem power_keeps (i) : InjOn ((powersTower F e).finish i)
    ((powersTower F e).atStage i '' (runs F e i).pending e i) := by
  apply Tower.keep
  · exact fun j k m => rows_grow F e (Nat.succ_le_succ m)
  rintro j _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
  exact (row_step F e j).2.1 u hu v hv he

theorem power_tests : (powersTower F e).Protected e seedWords.ball := by
  have incl (i) : (powersTower F e).tests e seedWords.ball i ⊆ (runs F e i).pending e i := by
    intro g hg
    obtain ⟨j,hj,k⟩ := mem_iUnion₂.mp hg
    exact rows_grow F e (Nat.succ_le_succ hj) (Or.inr k)
  rintro i _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
  exact (row_step F e i).2.1 u (incl i hu) v (incl i hv) he

end
end IU1077.Cap.Filling
