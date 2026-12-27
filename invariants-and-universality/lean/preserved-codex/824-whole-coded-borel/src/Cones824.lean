import ConesBase824
import AlgCone824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Degree
open Relative Run
universe u
variable {M N : Sets.{u}} (h : ZF M) (j : Inner M N)
variable {p q r : M.obj}

include h in
/-- Weaving the cone base into the even positions forces every reduction
of the woven real to compute that base. This is the precise composition
needed here, without assuming the full transitivity theorem. -/
theorem cone_tail_cofinal {P : M.obj → Prop} (a : cone M P) :
    cofinalReal M (fun x => ∀ y, real M y → tle M x y → P y) := by
  obtain ⟨c,rc,v⟩ := a
  obtain ⟨D,d⟩ := affine_exists h true
  intro b rb
  obtain ⟨x,w⟩ := weave_exists h d rc rb
  exact ⟨x,w.1,(weave_projections h d w).2,
    fun y ry t => v y ry (weave_left_compose h d w ry t)⟩

include h in
theorem cone_across_cofinal (a : cone M (fun x => I M p x r)) :
    cofinalReal M (fun x => across M p x r) := by
  intro b rb
  obtain ⟨x,rx,t,e⟩ := cone_tail_cofinal h a b rb
  exact ⟨x,rx,t,fun y ry u => e y ry u.1⟩

theorem inner_across_cofinal (cq : code M q) (a : absoluteness M p q) (rr : real M r)
    (v : cone N (fun x => I N (j.i p) x (j.i r))) :
    cofinalReal M (fun x => across M p x r) :=
  across_cofinal_in j cq a rr (cone_across_cofinal j.outside v)

theorem refute_inner_negative (cq : code M q) (a : absoluteness M p q) (rr : real M r)
    (v : cone N (fun x => I N (j.i p) x (j.i r))) :
    ¬ cone M (fun x => ¬ across M p x r) :=
  cofinal_iff.mp (inner_across_cofinal j cq a rr v)

theorem inner_code_cofinal (cq : code M q) (a : absoluteness M p q) (rr : real M r)
    (v : cone N (fun x => I N (j.i p) x (j.i r))) :
    cofinalReal M (fun x => I M q x r) :=
  across_coded_cofinal j.inside a rr (inner_across_cofinal j cq a rr v)

theorem inner_code_no_failures (cq : code M q) (a : absoluteness M p q) (rr : real M r)
    (v : cone N (fun x => I N (j.i p) x (j.i r))) :
    ¬ cone M (fun x => ¬ I M q x r) :=
  cofinal_iff.mp (inner_code_cofinal j cq a rr v)

theorem inner_hits (cq : code M q) (a : absoluteness M p q)
    (v : ∀ r, real N r → cone N (fun x => I N (j.i p) x r)) :
    ∀ r, real M r → ∀ b, real M b → ∃ x, real M x ∧ tle M b x ∧
      I M q x r ∧ across M p x r ∧ I M p x r := by
  intro r rr b rb
  obtain ⟨x,rx,t,g⟩ := inner_across_cofinal j cq a rr (v _ ((j.real_iff _).mpr rr)) b rb
  exact ⟨x,rx,t,(a (same j.inside) rx rr).mpr g,g,across_self j.inside rx g⟩

end Brief824.Degree
