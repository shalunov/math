import IU221Classes
open IU16410 IU823FO IU821FO IU222FO
noncomputable section
namespace IU221FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}
variable {I e a Y F H : M.obj}


/-- Reuse the head of x and the tail of y. -/
def blend (n : N M) (x y : Real M) :=
  tape (fun i => if lo i < n then bit x i else bit y i)

def patch (w : N M) (x : Real M) :=
  tape (fun i => if i < lo w then look w i else bit x i)

theorem blendD (b : Num A i) (u : RV A x) (v : RV A y) :
    RV A (fun t => blend (i t) (x t) (y t)) := by
  unfold blend; apply FnV.tape
  let z := Num.norm (V.last A)
  exact Num.cond (z.lo.lt b.up) (bitD u.up z) (bitD v.up z)

theorem patchD (b : Num A i) (u : RV A x) :
    RV A (fun t => patch (i t) (x t)) := by
  unfold patch; apply FnV.tape
  let z := Num.norm (V.last A)
  exact Num.cond (z.lt b.up.lo) (b.up.look z) (bitD u.up z)

theorem blend_bit (n : N M) (x y : Real M) (j : N M) :
    bit (blend n x y) j = if lo j < n then bit x j else bit y j := by
  have h : Inside (fun i => if lo i < n then bit x i else bit y i) :=
    graph_exists (by jl)
  rw [blend,h.bit_tape]
  split <;> exact bit_bool _ _

theorem patch_bit (w : N M) (x : Real M) (j : N M) :
    bit (patch w x) j = if j < lo w then bool (look w j) else bit x j := by
  have h : Inside (fun i => if i < lo w then look w i else bit x i) :=
    graph_exists (by jl)
  rw [patch,h.bit_tape]
  split
  · rfl
  · exact bit_bool _ _

variable {r t y z : Real M} {n w : N M}
theorem patch_cyl (w : N M) (x : Real M) : InCyl (patch w x) w :=
  fun i hi => by rw [patch_bit,ite_eq_left hi]

theorem tail_patch (w : N M) (x : Real M) : RowTail (patch w x) x := by
  intro i
  exact ⟨lo w,fun j h => by rw [patch_bit,ite_eq_right (nlt (ll h (cpR i j)))]⟩

theorem patch_move (w : N M) (h : Agree r t n) :
    Agree (patch w r) (patch w t) n := by
  intro i hi
  rw [patch_bit,patch_bit,h i hi]

theorem blend_move (w : N M) (h : Agree r t n) (e : Agree y z n) :
    Agree (blend w r y) (blend w t z) n := by
  intro i hi
  rw [blend_bit,blend_bit,h i hi,e i hi]

theorem blend_same (n : N M) (x : Real M) : blend n x x = x :=
  Real.by_bit fun i => by simp only [blend_bit,ite_self]

theorem blend_tail (n : N M) (h : RowTail r t) (x : Real M) :
    RowTail (blend n r x) (blend n t x) := by
  intro i
  obtain ⟨b,hb⟩ := h i
  exact ⟨b,fun j hj => by rw [blend_bit,blend_bit,hb _ hj]⟩

def Link (I e a F : M.obj) (n : N M) (y x : Real M) :=
  cell I e a F x = cell I e a F (blend n x y)

theorem link_tail {y : Real M} (h : RowTail r t) (d : Link I e a F n y r) :
    Link I e a F n y t :=
  (unchanged I e a F h).symm.trans (d.trans (unchanged I e a F (blend_tail n h y)))

end IU221FO
