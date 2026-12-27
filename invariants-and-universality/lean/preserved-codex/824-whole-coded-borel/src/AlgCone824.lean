import AlgLeast824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
open IU16410
namespace Brief824.Degree
open Syntax Indexed Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {x y z D u : M.obj}

include h
/-- An arbitrary internal program can be entered at twice its input.
This gives the left projection even after changing the oracle by a reduction. -/
theorem even_reduction (d : affine M true D) (ry : real M y)
    (e : ∀ i, nat M i → M.app x i = M.app z (M.app D i)) (a : tle M z y) :
    tle M x y := by
  obtain ⟨k,o,g,j,r,nk,mo,mg,mj,mr,s⟩ := a
  let p : Program M := ⟨k,o,g,j,r⟩
  have u : program p := ⟨nk,mo,mg,mj,mr⟩
  obtain ⟨f,A,B,m,w,c,_⟩ := front_exists h true u u
  refine ⟨_,_,_,_,_,m.1,m.2.1,m.2.2.1,m.2.2.2.1,m.2.2.2.2,?_⟩
  intro n nn
  obtain ⟨J,t,v⟩ := affine_step h true
  have o : orbit M D J := ⟨d.1,d.2.1,fun i ni =>
    (d.2.2 i ni).trans (v _ (d.1.2 _ ni).1).symm⟩
  have h₀ : reached f y n M.empty M.empty (M.app D n) := by
    refine consume h m ry t o nn ?_
    intro i j ni nj a'
    rw [v j nj]
    exact read_inc h w.2.2.1 (read_inc h w.2.1 (read_take h w.1 ni a'))
  have h₁ := reload h m ry w.2.2.2.1 w.2.2.2.2.1 (c.1.2 _ h.zero_nat).1
    (d.1.2 _ nn).1 (read_dec h w.1 h₀)
  exact dispatch h m ry c h₁ (x := z) (z := x) (s _ (d.1.2 _ nn).1) (e n nn)

theorem weave_left_compose (d : affine M true D) (w : weave M D x y z) (ru : real M u)
    (a : tle M z u) : tle M x u :=
  even_reduction h d ru w.2.1 a
end Brief824.Degree
