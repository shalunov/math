import IUOverlap

/-! Transfer the overlap estimate to the actual four nested finite indices. -/
noncomputable section
open Function Equiv
namespace ToralAbC.Symbolic.Expansion
open Feldman
variable (S : Sizes) {D K : ℕ}

def count (D K : ℕ) := D * (B S D K * (S.H*S.H))
theorem count_eq : K * count S D K = M S D K := (mul_assoc _ _ _).symm
theorem period_eq : span S.V (K*count S D K) S.scale = L S D K := by
  rw [count_eq];rfl
theorem total_eq : count S D K * span S.V (K*count S D K) S.scale = D * width S D K := by
  rw [period_eq];unfold count width W; ring

theorem count_ge (hD : 4 ≤ D) : 4 ≤ count S D K :=
  hD.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Bpos S D K) (Nat.mul_pos S.ph S.ph)))

def flatten (d : Fin D) (x : Fin (B S D K)) (y : Fin (S.H*S.H)) : Fin (count S D K) :=
  finProdFinEquiv (d,finProdFinEquiv (x,y))

theorem flatten_order (b : Bool) (d : Fin D) (x : Fin (B S D K)) (y : Fin (S.H*S.H)) :
    order b (flatten S d x y) = flatten S (order b d) (order b x) (order b y) := by
  exact (order_pair b d (finProdFinEquiv (x,y))).trans
    (congrArg (fun z => finProdFinEquiv (order b d,z)) (order_pair b x y))

theorem cell_pos (d : Fin D) (x : Fin (B S D K)) (y : Fin (S.H*S.H)) (i : Fin (L S D K)) :
    L S D K * (flatten S d x y).val + i.val = (cell S d x y i).val := by
  change L S D K * (y.val+S.H*S.H*x.val+(B S D K*(S.H*S.H))*d.val) + i.val =
    i.val + L S D K*y.val + W S D K*x.val + width S D K*d.val
  unfold width W
  ring

theorem rank_pos (a : Fin K) (d : Fin D) (x : Fin (B S D K)) (y : Fin (S.H*S.H)) :
    (rank a (flatten S d x y)).val = (fineIndex S a d x y).val := by
  change y.val + S.H*S.H*x.val + (B S D K*(S.H*S.H))*d.val + count S D K*a.val =
    y.val + S.H*S.H*x.val + (B S D K*(S.H*S.H))*(d.val+D*a.val)
  unfold count
  ring

def lookup {X : Type} {n : ℕ} (f : Fin n → X) (i : ℕ) : Option X :=
  if h : i < n then some (f ⟨i,h⟩) else none

theorem eval_cell (f : Fin (D * width S D K) → Fin (letters S)) (d : Fin D)
    (x : Fin (B S D K)) (y : Fin (S.H*S.H)) (i : Fin (L S D K)) :
    lookup f (L S D K * (flatten S d x y).val+i.val) = some (f (cell S d x y i)) := by
  rw [cell_pos,lookup,dite_eq_left (cell S d x y i).isLt]

theorem translate_cells (a : Fin K) (b : Bool) (σ : Perm (Fin (letters S))) :
    Cells S.V S.scale a b (lookup (translate S (D := D) a b σ)) (count S D K) := by
  unfold Cells
  rw [period_eq]
  dsimp only
  intro z i hi j hj
  have hz : ∃ (d : Fin D) (x : Fin (B S D K)) (y : Fin (S.H*S.H)), z = flatten S d x y := by
    obtain ⟨⟨d,p⟩,hp⟩ := (finProdFinEquiv (m := D) (n := B S D K * (S.H*S.H))).surjective z
    obtain ⟨⟨x,y⟩,rfl⟩ := finProdFinEquiv.surjective p
    exact ⟨d,x,y,hp.symm⟩
  obtain ⟨d,x,y,rfl⟩ := hz
  rw [eval_cell S _ d x y ⟨i,hi⟩, eval_cell S _ d x y ⟨j,hj⟩,
    Option.some.injEq,translate,translate,Equiv.apply_eq_iff_eq,order_cell,order_cell,
    cell_iff,flatten_order,rank_pos]
  have hh (r : Fin (M S D K)) (u v : Fin (span S.V (M S D K) S.scale)) :
      pattern r (order b u) = pattern r (order b v) ↔
      letter S.V (run S.V S.scale r.val) u.val = letter S.V (run S.V S.scale r.val) v.val := by
    rw [order_pattern,order_pattern,Equiv.apply_eq_iff_eq,← Fin.val_inj,formula,formula]
    rfl
  exact hh _ ⟨i,hi⟩ ⟨j,hj⟩

theorem translated_readable (hs : 8 ≤ S.V) (hD : 4 ≤ D) (a t : Fin K)
    (b c : Bool) (σ τ : Perm (Fin (letters S))) {u m : ℕ} (hu : 0 < u)
    (hend : u+m ≤ D*width S D K) (hm : (D*width S D K)/2 ≤ m) :
    ∃ i : Fin m, translate S a b σ (D := D) ⟨u+i.val,by omega⟩ ≠
      translate S t c τ (D := D) ⟨i.val,by omega⟩ := by
  by_contra! he
  apply skew_readable hs S.scale_pos (count_ge S hD) (translate_cells S a b σ)
    (translate_cells S t c τ) hu (m := m) (by rw [total_eq];exact hend) (by rw [total_eq];exact hm)
  intro i hi
  rw [lookup,lookup,dite_eq_left (by omega),dite_eq_left (by omega)]
  exact congrArg some (he ⟨i,hi⟩)

end ToralAbC.Symbolic.Expansion
