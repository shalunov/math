module
public import SKEstimate

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}
variable {α γ M : Type}

def positions [AddCommMonoid M] (ts : List α) (f : α → M) := (ts.map f).sum

theorem pos_cons [AddCommMonoid M] (a : α) (ts : List α) (f : α → M) :
    positions (a::ts) f = f a + positions ts f := by simp [positions]

theorem pos_append [AddCommMonoid M] (ts us : List α) (f : α → M) :
    positions (ts++us) f = positions ts f + positions us f := by simp [positions]

theorem pos_map [AddCommMonoid M] (ts : List α) (g : α → γ) (f : γ → M) :
    positions (ts.map g) f = positions ts (fun t => f (g t)) := by
  simp [positions,Function.comp_def]

theorem pos_flat [AddCommMonoid M] (ts : List α) (g : α → List γ) (f : γ → M) :
    positions (ts.flatMap g) f = positions ts (fun t => positions (g t) f) := by
  induction ts with
  | nil => rfl
  | cons a ts ih => rw [List.flatMap_cons,pos_append,ih,pos_cons]

theorem pos_fin [AddCommMonoid M] (q : Finset α) (f : α → M) :
    positions q.toList f = ∑ i ∈ q, f i := by
  classical
  simp [positions]

theorem pos_eq [AddCommMonoid M] {ts : List α} {f g : α → M} (e : ∀ a ∈ ts, f a = g a) :
    positions ts f = positions ts g := by
  unfold positions
  rw [List.map_congr_left e]

theorem pos_le {ts : List α} {f g : α → ℝ} (e : ∀ a ∈ ts, f a ≤ g a) :
    positions ts f ≤ positions ts g := by
  induction ts with
  | nil => exact le_rfl
  | cons a ts ih =>
    rw [pos_cons,pos_cons]
    exact add_le_add (e a List.mem_cons_self) (ih fun b h => e _ (List.mem_cons_of_mem _ h))

theorem pos_add [AddCommMonoid M] (ts : List α) (f g : α → M) :
    positions ts (fun a => f a + g a) = positions ts f + positions ts g :=
  List.sum_map_add

theorem pos_comm [AddCommMonoid M] (ts : List α) (us : List γ) (f : α → γ → M) :
    positions ts (fun t => positions us (f t)) =
    positions us (fun u => positions ts (fun t => f t u)) := by
  induction ts with
  | nil => simp [positions]
  | cons t ts ih => simp only [pos_cons,ih,pos_add]

theorem pos_left [Semiring M] (ts : List α) (c : M) (f : α → M) :
    positions ts (fun a => c * f a) = c * positions ts f := List.sum_map_mul_left ts f c

theorem pos_right [Semiring M] (ts : List α) (c : M) (f : α → M) :
    positions ts (fun a => f a * c) = positions ts f * c := List.sum_map_mul_right ts f c

theorem pos_norm {ts : List α} {f : α → ℂ} {g : α → ℝ} (e : ∀ a ∈ ts, ‖f a‖ ≤ g a) :
    ‖positions ts f‖ ≤ positions ts g := by
  induction ts with
  | nil => simp [positions]
  | cons a ts ih =>
    rw [pos_cons,pos_cons]
    exact (norm_add_le _ _).trans (add_le_add (e _ List.mem_cons_self)
      (ih fun b h => e _ (List.mem_cons_of_mem _ h)))

-- REPORTS
end SK
end
end
#check SK.pos_cons
#print axioms SK.pos_cons
#check SK.pos_append
#print axioms SK.pos_append
#check SK.pos_map
#print axioms SK.pos_map
#check SK.pos_flat
#print axioms SK.pos_flat
#check SK.pos_fin
#print axioms SK.pos_fin
#check SK.pos_eq
#print axioms SK.pos_eq
#check SK.pos_le
#print axioms SK.pos_le
#check SK.pos_add
#print axioms SK.pos_add
#check SK.pos_comm
#print axioms SK.pos_comm
#check SK.pos_left
#print axioms SK.pos_left
#check SK.pos_right
#print axioms SK.pos_right
#check SK.pos_norm
#print axioms SK.pos_norm
