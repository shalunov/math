import IU234Repeat

/-! Synchronize over every old prefix. Take the least admissible length
of common filler, then the first free dyadic block. -/
noncomputable section
open Set Filter Topology Function
namespace IU234.Placement
open scoped Classical

def Covers (U : Set Tape) (m N : ℕ) (t : Tape) :=
  m ≤ N ∧ ∀ x : Tape, (∀ i, m ≤ i → i < N → x i = t i) → x ∈ U

/-- Specialize the checked simultaneous filler to a constant observation.
The stage ranges over *all* Boolean prefixes of length m. -/
theorem synchronize {U : Set Tape} (op : IsOpen U) (d : Dense U) (m : ℕ) :
    ∃ N t, Covers U m N t := by
  let u : ℕ → Reading.{0} harmonic := fun _ =>
    { Y := fun _ => ℝ
      met := fun _ => inferInstance
      read := fun _ _ => 0
      hom := by
        intro x y _
        simp only [dist_self]
        exact tendsto_const_nhds }
  let a : Fusion.Stage m :=
    { m := m, a := fun x => mix m x zero, prev := 0
      dep := by
        intro x y h
        funext i
        by_cases hi : i < m
        · simp only [mix,hi,ite_true,h i hi]
        · simp only [mix,hi,ite_false] }
  have good : Good u univ := fun _ _ => continuousOn_const
  obtain ⟨_,N,t,_,mn,fit⟩ := filler u univ U isOpen_univ.isGδ dense_univ op d good 0 m a.a a.fin 0
  refine ⟨N,t,mn,fun x h => ?_⟩
  let z := mix m t x
  have hz : Ag N z t := by
    intro i hi
    by_cases hm : i < m
    · exact ite_eq_left hm
    · exact (ite_eq_right hm).trans (h i (le_of_not_gt hm) hi)
  have e : mix m (a.a x) z = x := by
    funext i
    by_cases hm : i < m <;> simp [a,z,mix,hm]
  exact e ▸ fit.1 z hz x

def free (k N : ℕ) : ℕ :=
  Nat.find (show ∃ j, k ≤ j ∧ N ≤ edge j from
    ⟨max k N,le_max_left _ _,(le_max_right _ _).trans (edge_strict.id_le _)⟩)

theorem free_spec (k N : ℕ) : k ≤ free k N ∧ N ≤ edge (free k N) := by
  unfold free
  exact Nat.find_spec (p := fun j => k ≤ j ∧ N ≤ edge j) _

theorem free_min {k N j : ℕ} (h : k ≤ j) (b : N ≤ edge j) : free k N ≤ j := by
  unfold free
  exact Nat.find_min' _ ⟨h,b⟩

structure Frame (U : Set Tape) (m : ℕ) where
  N : ℕ
  t : Tape
  forces : Covers U m N t
  shortest : ∀ n s, Covers U m n s → N ≤ n

def frame {U : Set Tape} (op : IsOpen U) (d : Dense U) (m : ℕ) : Frame U m :=
  let H := synchronize op d m
  let s := Nat.find_spec H
  ⟨Nat.find H,Classical.choose s,Classical.choose_spec s,
    fun _ t h => Nat.find_min' H ⟨t,h⟩⟩

structure Schedule (U : ℕ → Set Tape) where
  m : ℕ → ℕ
  start : m 0 = 0
  f : ∀ k, Frame (U k) (m k)
  advance : ∀ k, m (k+1) = edge (free k (f k).N + 1)

def schedule {U : ℕ → Set Tape} (op : ∀ k, IsOpen (U k)) (d : ∀ k, Dense (U k)) :
    Schedule U :=
  let m : ℕ → ℕ := Nat.rec 0 (fun k r => edge (free k (frame (op k) (d k) r).N + 1))
  ⟨m,rfl,fun k => frame (op k) (d k) (m k),fun _ => rfl⟩

namespace Schedule
variable {U : ℕ → Set Tape} (s : Schedule U)

def slot (k : ℕ) := free k (s.f k).N

theorem free_first (k : ℕ) :
    k ≤ s.slot k ∧ (s.f k).N ≤ edge (s.slot k) ∧
      ∀ j, k ≤ j → (s.f k).N ≤ edge j → s.slot k ≤ j :=
  ⟨(free_spec _ _).1,(free_spec _ _).2,fun _ => free_min⟩

theorem next_edge (k : ℕ) : s.m (k+1) = edge (s.slot k+1) := s.advance _

theorem before (k : ℕ) : s.m k ≤ edge (s.slot k) :=
  (s.f k).forces.1.trans (s.free_first k).2.1

theorem increase : StrictMono s.m := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [s.next_edge]
  exact (s.before k).trans_lt (edge_strict (Nat.lt_succ_self _))

theorem ordered : StrictMono s.slot := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h := s.before (k+1)
  rw [s.next_edge] at h
  exact edge_strict.le_iff_le.mp h

end Schedule
end IU234.Placement
