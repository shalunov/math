import IU1077NormalRequest
import IU1077FullLimit
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

def normal_round (e : ℕ → Seed) (i : ℕ) (W : Frame) : Frame :=
  let t := normal_request W.attained (e i) (W.small e i)
  ⟨t.choose,t.choose_spec.1,W.pending e i,W.small e i⟩

variable (F : Frame) (e : ℕ → Seed)

def normal_frames : ℕ → Frame
  | 0 => F
  | n+1 => normal_round e n (normal_frames n)

abbrev normal_row (n : ℕ) := (normal_frames F e n).lvl

theorem normal_next (i : ℕ) :
    (normal_row F e i).N ≤ (normal_row F e (i+1)).N ∧
      keeps (normal_row F e i) (normal_row F e (i+1)) ((normal_frames F e i).pending e i) ∧
      IsOfFinOrder ((normal_row F e (i+1)).π (e i)) ∧ Full (normal_row F e (i+1)) (e i) :=
  (normal_request (normal_frames F e i).attained (e i)
    ((normal_frames F e i).small e i)).choose_spec.2

def normal_tower : Tower Seed where
  N i := (normal_row F e i).N
  normal i := (normal_row F e i).normal
  mono := monotone_nat_of_le_succ (fun i => (normal_next F e i).1)

theorem normal_carry : Monotone (fun n => (normal_frames F e n).carry) :=
  monotone_nat_of_le_succ (fun _ _ w => Or.inl w)

theorem normal_protect : (normal_tower F e).Protected e seedWords.ball ∧
    keeps F.lvl ⟨(normal_tower F e).total,(normal_tower F e).totalNormal⟩ F.carry := by
  let A := normal_tower F e
  have c (i : ℕ) : A.tests e seedWords.ball i ⊆ (normal_frames F e i).pending e i := by
    intro g hg
    obtain ⟨j,hj,k⟩ := mem_iUnion₂.mp hg
    exact normal_carry F e (Nat.succ_le_succ hj) (Or.inr k)
  constructor
  · rintro i _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
    exact (normal_next F e i).2.1 _ (c i hu) _ (c i hv) he
  have all : ∀ i, InjOn (A.finish i) (A.atStage i '' (normal_frames F e i).pending e i) := by
    apply A.keep
    · exact fun j k m => normal_carry F e (Nat.succ_le_succ m)
    rintro j _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
    exact (normal_next F e j).2.1 _ hu _ hv he
  exact fun x hx y hy t => all 0 ⟨x,Or.inl hx,rfl⟩ ⟨y,Or.inl hy,rfl⟩ t

end
end IU1077.Cap.Filling
