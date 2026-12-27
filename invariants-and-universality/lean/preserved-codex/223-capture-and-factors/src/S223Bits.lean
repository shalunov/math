import S223Core
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Slice
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}

def left (M : Model.{u}) := (0 : N M).v
def right (M : Model.{u}) := (1 : N M).v
def two (M : Model.{u}) := M.pair (left M) (right M)

theorem neq (M : Model.{u}) : right M ≠ left M := fun h => nz (M:=M) (N.ext h)
theorem ml (M : Model.{u}) : M.mem (left M) (two M) := (M.pair_spec _ _ _).mpr (.inl rfl)
theorem mr (M : Model.{u}) : M.mem (right M) (two M) := (M.pair_spec _ _ _).mpr (.inr rfl)

theorem ct (M : Model.{u}) : CountableIn M (two M) := by
  apply countable_sub (countable_omega M)
  intro i hi
  rcases (M.pair_spec _ _ _).mp hi with rfl|rfl
  · exact (0 : N M).ok
  · exact (1 : N M).ok

theorem split_two (M : Model.{u}) :
    Complement M (two M) (single M (left M)) (single M (right M)) := by
  intro z
  rw [two,single_mem,single_mem,M.pair_spec]
  exact ⟨fun e => ⟨.inr e,e.symm ▸ neq M⟩,fun h => h.1.resolve_left h.2⟩

def side (i : N M) := (hi (div2 i)).v
def idx (i : N M) := lo (div2 i)
def index (j : M.obj) (i : N M) := if j = left M then ev i else S (ev i)

theorem decomp (i : N M) :
    M.mem (side i) (two M) ∧ index (side i) (idx i) = i := by
  rcases parity i with ⟨j,rfl|rfl⟩
  · simp only [side,idx,div_even,hi_cp,lo_cp]
    exact ⟨ml M,ite_eq_left (rfl : left M = left M)⟩
  · simp only [side,idx,div_odd,hi_cp,lo_cp]
    exact ⟨mr M,ite_eq_right (neq M)⟩

theorem reindex (h : M.mem j (two M)) (i : N M) :
    side (index j i) = j ∧ idx (index j i) = i := by
  rcases (M.pair_spec _ _ _).mp h with rfl|rfl
  · simp only [index,ite_true,side,idx,div_even,lo_cp,hi_cp,left,and_self]
  · rw [index,ite_eq_right (neq M)]
    simp only [side,idx,div_odd,lo_cp,hi_cp,right,and_self]

def halve (x : Real M) (j : M.obj) := tape (fun i => bit x (index j i))

theorem halveD (x : Real M) : RV (base M) (halve x) := by
  apply FnV.tape
  unfold FnV index ev
  cp223

theorem halve_bit (x : Real M) (j : M.obj) (i : N M) :
    bit (halve x j) i = bit x (index j i) := by
  have d : Inside (fun i => bit x (index j i)) := graph_exists (by unfold index ev; cp223)
  exact (d.bit_tape i).trans (bit_bool _ _)

def merge (M : Model.{u}) (r : M.obj) := join (row M r (left M)) (row M r (right M))

theorem merge_bit (r : M.obj) (i : N M) :
    bit (merge M r) i = bit (row M r (side i)) (idx i) := by
  rcases parity i with ⟨j,rfl|rfl⟩
  · simp only [side,idx,div_even,hi_cp,lo_cp]
    exact (join_spec _ _ j).1
  · simp only [side,idx,div_odd,hi_cp,lo_cp]
    exact (join_spec _ _ j).2

theorem recover (x : Real M) : merge M (rowsOf M (two M) (halve x)) = x := by
  apply Real.by_bit
  intro i
  rw [merge_bit,row_rowsOf (halveD x) (decomp i).1,halve_bit,(decomp i).2]

end IU223FO.Slice
