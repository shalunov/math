import IU1077FillingRequests
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Development Function Subgroup Set

/-- Data at a finite stage. Retain words in Seed, so no section between
successive quotients needs to be compatible with the future. -/
structure Frame where
  lvl : Stage
  attained : Reached lvl
  carry : Set Seed
  finite : carry.Finite

def Frame.marks (w : Frame) (e : ℕ → Seed) (i : ℕ) :=
  (range fun j : Fin i => sample w.lvl.π j.val) ∪
  ⋃ k ∈ Iic i, range fun j : Fin i =>
    conjBy (e k) (sample (w.lvl.π ∘ conjBy (e k)) j.val)

def Frame.pending (w : Frame) (e : ℕ → Seed) (i : ℕ) :=
  w.carry ∪ (seedWords.ball i ∪ w.marks e i)

theorem Frame.small (w : Frame) (e : ℕ → Seed) (i : ℕ) : (w.pending e i).Finite :=
  w.finite.union ((seedWords.ball_finite i).union ((finite_range _).union
    ((finite_Iic i).biUnion fun _ _ => finite_range _)))

variable (ns : ¬ Stops) (e : ℕ → Seed) (l : ℕ → List Seed)

include ns in
theorem getNext (i : ℕ) (w : Frame) :
    ∃ M : Stage, Reached M ∧ w.lvl.N ≤ M.N ∧ keeps w.lvl M (w.pending e i) ∧
      answered M (task e l i) ∧ Taken w.lvl (task e l i) M :=
  answer ns w.attained (w.pending e i) (w.small e i) (task e l i)

def nextFrame (i : ℕ) (w : Frame) : Frame :=
  ⟨(getNext ns e l i w).choose,(getNext ns e l i w).choose_spec.1,
    w.pending e i,w.small e i⟩

def history : ℕ → Frame
  | 0 => ⟨origin,.start,∅,finite_empty⟩
  | i+1 => nextFrame ns e l i (history i)

abbrev atLevel (i) := (history ns e l i).lvl

theorem advance (i) :
    (atLevel ns e l i).N ≤ (atLevel ns e l (i+1)).N ∧
    keeps (atLevel ns e l i) (atLevel ns e l (i+1)) (history ns e l i|>.pending e i) ∧
    answered (atLevel ns e l (i+1)) (task e l i) ∧
    Taken (atLevel ns e l i) (task e l i) (atLevel ns e l (i+1)) :=
  (getNext ns e l i (history ns e l i)).choose_spec.2

def series : Tower Seed where
  N i := (atLevel ns e l i).N
  normal i := (atLevel ns e l i).normal
  mono := monotone_nat_of_le_succ (fun i => (advance ns e l i).1)

theorem carry_mono : Monotone (fun i => (history ns e l i).carry) := by
  apply monotone_nat_of_le_succ
  intro n _ h
  exact Or.inl h

theorem covers (i) :
    (series ns e l).tests e seedWords.ball i ⊆ (history ns e l i).pending e i := by
  intro g hg
  obtain ⟨j,hj,k⟩ := mem_iUnion₂.mp hg
  have hm : j+1 ≤ i+1 := Nat.succ_le_succ hj
  apply (carry_mono ns e l hm)
  exact Or.inr k

theorem protected_tests : (series ns e l).Protected e seedWords.ball := by
  rintro i _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
  exact (advance ns e l i).2.1 _ (covers ns e l i hx) _ (covers ns e l i hy) he

theorem stage_ok (i) : Eligible (atLevel ns e l i) := (history ns e l i).attained.ready

end
end IU1077.Cap.Filling
