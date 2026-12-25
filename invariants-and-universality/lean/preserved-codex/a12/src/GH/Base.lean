import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card

open scoped ENat
namespace GH
variable {X : Type*}
def Near (G : SimpleGraph X) (n : ℕ) (v w : X) := G.edist v w ≤ (n : ℕ∞)
def thick (G : SimpleGraph X) (r : ℕ) (S : Set X) : Set X := {v | ∃ w ∈ S, Near G r v w}
inductive F (G : SimpleGraph X) (n : ℕ) (S : Set X) (v : X) : X → Prop
  | start : v ∈ S → F G n S v v
  | step {w u} : F G n S v w → Near G n w u → u ∈ S → F G n S v u
def Bound (G : SimpleGraph X) (n : ℕ) (S : Set X) (b : ℕ) :=
  ∀ ⦃v w⦄, F G n S v w → Near G b v w

variable {G : SimpleGraph X} {n m t b : ℕ} {v w u : X} {R T : Set X}
theorem near_self (G : SimpleGraph X) (n : ℕ) (v : X) : Near G n v v := by simp [Near]
theorem near_symm (h : Near G n v w) : Near G n w v := by
  rwa [Near, SimpleGraph.edist_comm]
theorem near_mono (h : Near G n v w) (hn : n ≤ m) : Near G m v w :=
  le_trans h (Nat.cast_le.mpr hn)
theorem near_add (h : Near G n v w) (k : Near G m w u) : Near G (n+m) v u := by
  rw [Near, Nat.cast_add]
  exact SimpleGraph.edist_triangle.trans (add_le_add h k)
theorem near_reach (h : Near G n v w) : G.Reachable v w :=
  SimpleGraph.reachable_of_edist_ne_top (lt_of_le_of_lt h (ENat.natCast_lt_top n)).ne
theorem near_succ : Near G (n+1) v w ↔ v = w ∨ ∃ u, G.Adj v u ∧ Near G n u w := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := (near_reach h).exists_walk_length_eq_edist
    have hl : p.length ≤ n+1 := Nat.cast_le (α := ℕ∞) |>.mp (hp.trans_le h)
    cases p with
    | nil => exact .inl rfl
    | cons e q => exact .inr ⟨_, e, q.edist_le.trans (Nat.cast_le.mpr (Nat.le_of_succ_le_succ hl))⟩
  · rintro (rfl | ⟨u,e,h⟩)
    · exact near_self _ _ _
    · have he : Near G 1 v u := by simp [Near, SimpleGraph.edist_eq_one_iff_adj.mpr e]
      exact near_mono (near_add he h) (by omega)

theorem ball_fin (G : SimpleGraph X) [G.LocallyFinite] (n : ℕ) (v : X) :
    {w | Near G n v w}.Finite := by
  induction n generalizing v with
  | zero => simp [Near]
  | succ n ih =>
    refine (((Set.toFinite (G.neighborSet v)).biUnion (fun u _ => ih u)).insert v).subset ?_
    intro w h
    rcases near_succ.mp h with rfl | ⟨u,e,k⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_biUnion e k)

theorem F.left (h : F G n R v w) : v ∈ R := by induction h <;> assumption
theorem F.right (h : F G n R v w) : w ∈ R := by cases h <;> assumption
theorem F.trans (h : F G n R v w) (k : F G n R w u) : F G n R v u := by
  induction k with
  | start => exact h
  | step _ e z ih => exact ih.step e z
theorem F.symm (h : F G n R v w) : F G n R w v := by
  induction h with
  | start hv => exact .start hv
  | step s e z ih => exact (F.step (.start z) (near_symm e) s.right).trans ih
theorem F.mono (h : F G n R v w) (hs : R ⊆ T) (hn : n ≤ m) : F G m T v w := by
  induction h with
  | start hv => exact .start (hs hv)
  | step _ e z ih => exact ih.step (near_mono e hn) (hs z)
theorem F.project (h : F G n R v w) (hs : R ⊆ thick G t T) {a b : X}
    (ha : a ∈ T) (hv : Near G t v a) (hb : b ∈ T) (hw : Near G t w b) :
    F G (t+n+t) T a b := by
  induction h generalizing b with
  | start =>
    exact .step (.start ha)
      (near_add (near_add (near_symm hv) (near_self G n v)) hw) hb
  | step s e _ ih =>
    obtain ⟨c,hc,k⟩ := hs s.right
    exact .step (ih hc k) (near_add (near_add (near_symm k) e) hw) hb
theorem thick_bound (h : Bound G m T b) (hn : t+n+t ≤ m) :
    Bound G n (thick G t T) (t+b+t) := by
  intro v w f
  obtain ⟨a,ha,hv⟩ := f.left
  obtain ⟨c,hc,hw⟩ := f.right
  have e := h ((f.project (Set.Subset.refl _) ha hv hc hw).mono (Set.Subset.refl _) hn)
  exact near_add (near_add hv e) (near_symm hw)
end GH
