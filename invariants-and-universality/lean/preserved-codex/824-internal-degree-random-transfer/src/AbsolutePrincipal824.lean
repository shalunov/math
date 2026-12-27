import CoinPositive824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
variable {p : M.obj}
def principal (M : Sets.{u}) (p q : M.obj) :=
  ∀ {B : Sets.{u}} (j : Inner M B) {f : B.obj}, represented B (j.i p) f →
    ∀ x r, real B x → real B r → (I B (j.i q) x r ↔ tle B r (B.app f x))
include h
theorem principal_absolute (cp : code M p) : ∃ q, code M q ∧ principal M p q := by
  let X : Output M := fun c _ => c.x
  let Y : Output M := fun c _ => c.y
  have rx : produces X := fun c _ => c.rx
  have ry : produces Y := fun c _ => c.ry
  have l : encoded h X := repeated h (left_code h)
  have r' : encoded h Y := repeated h (right_code h)
  let F := fun (c : Context M) (i : O M) => eval c.B (c.j.i p) c.x c.x (num c i).val
  have v : coded F := substitute h rx rx l l (given h cp)
  obtain ⟨Z,rz,z,e⟩ := realize_matrix h (repeated h v)
  obtain ⟨q,cq,t⟩ := export_code h (substitute h rz ry z r' (reducibility h))
  refine ⟨q,cq,?_⟩
  intro B j f g x r hx hr
  let c : Context M := ⟨B,j,x,r,hx,hr⟩
  have a : Z c (zero h) = B.app f x := by
    refine j.outside.bit_ext (rz c (zero h)) (ZF.real_image g hx) ?_
    intro i ni
    obtain ⟨k,nk,rfl⟩ := j.nat_back ni
    exact (e c (zero h) ⟨k,nk⟩).symm.trans ((mat_ok h (fun a _ => F a) c (zero h) ⟨k,nk⟩).trans
      (g.2.2 _ _ hx ((j.nat_iff _).mpr nk)).symm)
  have m := t c (zero h)
  change eval B (j.i q) x r (j.i M.empty) ↔ tle B r (Z c (zero h)) at m
  rw [j.empty,a] at m
  exact m

def functionStep (M : Sets.{u}) (p f : M.obj) :=
  ∃ (D : Sets.{u}) (j : Inner D M) (a g q t : D.obj),
    pureZFC D ∧ code D a ∧ j.i a = p ∧
    (∀ x, (∃ y, j.i y = x) ↔ inside M p x) ∧ (∀ y, inside D a y) ∧
    sharesOrdinals j ∧ j.i D.omega = M.omega ∧
    represented D a g ∧ Word.allBasic j.inside g ∧
    (∀ x, real D x → M.app f (j.i x) = j.i (D.app g x)) ∧
    code D q ∧ principal D a q ∧ insideStep j q t ∧
    (∀ x r, real M x → real M r → (I M (j.i q) x r ↔ tle M r (M.app f x))) ∧
    (∀ x r, real D x → real D r → (I D q x r ↔ tle D r (D.app g x))) ∧
    (∀ b r, real D b → real D r →
      ((∀ x, real M x → tle M (j.i b) x → tle M (j.i r) (M.app f x)) ↔
        ∀ x, real D x → tle D b x → tle D r (D.app g x)) ∧
      ((∀ x, real M x → tle M (j.i b) x → ¬tle M (j.i r) (M.app f x)) ↔
        ∀ x, real D x → tle D b x → ¬tle D r (D.app g x))) ∧
    (∀ b, real D b →
      ((∀ x, real M x → tle M (j.i b) x → tle M x (M.app f x)) ↔
        ∀ x, real D x → tle D b x → tle D x (D.app g x))) ∧
    (cone D (fun x => tle D x (D.app g x)) → cone M (fun x => tle M x (M.app f x)))
end Brief824.Degree
