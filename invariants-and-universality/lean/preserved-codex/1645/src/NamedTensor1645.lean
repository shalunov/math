import Bridge1645

/-! All tensor sorts can use the same abelian group. Its multilinear
operation is evaluated on representatives and then normalized. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645.Palette
open Cardinal IU1631 IU1632
open scoped Classical
universe u
variable {B D X I : Type u} [CompleteBooleanAlgebra B] [CommGroup X] {κ a : Cardinal.{u}}
variable (c : Palette B D X κ) (F : (I → X) → X)

def tensor : TensorName B I κ where
  input _ := c.group
  output := c.group
  op x := c.encode fun d => F fun i => c.decode (x i) d

variable {c F} [Finite I] (h : Rich c a F)
  {q : B} {x : I → Val B κ} {s : I → D → X}

include h in
theorem trackOp (hx : ∀ i, c.Track q (x i) (s i)) :
    c.Track q ((c.tensor F).op x) (fun d => F fun i => s i d) := by
  have ht := c.encoded (q := q) (c.closure F h.op (x := fun i => c.decode (x i))
    (fun i => c.hasDecode _))
  exact ⟨ht.mem,c.v.trans ht.eq (c.v.cong F (fun i => (hx i).eq))⟩

omit [Finite I] in
theorem tracksUpdate (i : I) {y : Val B κ} {t : D → X}
    (hx : ∀ i, c.Track q (x i) (s i)) (hy : c.Track q y t) :
    ∀ j, c.Track q (Function.update x i y j)
      (fun d => Function.update (fun k => s k d) i (t d) j) := by
  intro j
  by_cases he : j = i
  · subst j
    simpa only [Function.update_self] using hy
  · simpa only [Function.update_of_ne he] using hx j

include h in
theorem tensorLaws (add : ∀ x i y, F (Function.update x i (x i * y)) =
    F x * F (Function.update x i y)) : (c.tensor F).Laws ⊤ := by
  have ab : c.group.abelian ⊤ := by
    refine ⟨h.closed.laws,fun _ _ _ _ hx hy => ?_⟩
    exact ((c.track hx).mul (c.track hy) h.closed).same
      ((c.track hy).mul (c.track hx) h.closed) (fun _ => mul_comm _ _)
  refine ⟨fun _ => ab,ab,?_,?_,?_⟩
  · intro p _ x hx
    exact (trackOp h (fun i => c.track (hx i))).mem
  · intro p _ x y hx hy he
    exact (trackOp h (fun i => c.track (hx i))).le (trackOp h (fun i => c.track (hy i)))
      (c.v.cong F (fun i => (he i).trans (c.decode_congr _ _)))
  · intro p _ x hx i y hy
    have tx := fun j => c.track (hx j)
    have ty := c.track hy
    exact (trackOp h (tracksUpdate i tx ((tx i).mul ty h.closed))).same
      ((trackOp h tx).mul (trackOp h (tracksUpdate i tx ty)) h.closed)
        (fun d => add _ i (c.decode y d))

end IU1645.Palette
end
#print axioms IU1645.Palette.tensorLaws
