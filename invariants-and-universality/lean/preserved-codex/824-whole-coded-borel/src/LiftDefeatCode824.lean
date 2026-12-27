import LiftDefeatFamily824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M N : Sets.{u}} (h : ZF M)
variable {W E p u F G k l : M.obj} {F' G' : N.obj}

namespace LiftPlay

def test (W E p u k l q : M.obj) (side : Bool) :=
  ∀ {B : Sets.{u}} (j : Inner M B) {f g : B.obj},
    represented B (j.i k) f → represented B (j.i l) g → ∀ r, real B r →
    (event B (j.i q) r ↔ (event B (j.i u) r →
      Game.defeat j.outside (j.i W) (j.i E) (j.i p) (j.i u) (B.app g r) r (B.app f r) side))

include h
theorem defeat_code (w : works M W) (E : M.obj) (cp : code M p) (cu : code M u)
    (ck : code M k) (cl : code M l) (side : Bool) :
    ∃ q, code M q ∧ test (M:=M) W E p u k l q side := by
  obtain ⟨f,rf,ef,df⟩ := make_output h ck
  obtain ⟨g,rg,eg,dg⟩ := make_output h cl
  let X : Output M := fun c _ => c.x
  have rx : produces X := fun c _ => c.rx
  have ex : encoded h X := repeated h (left_code h)
  have domain := given h cu
  have loss := signed h (substitute h rg rx eg ex (given h cp)) (!side)
  have turn := signed h (substitute h rf rx ef ex (left_code h)) side
  have play := substitute h rg rf eg ef (follows_family h w E side)
  obtain ⟨q,cq,t⟩ := export_code h
    (disj h (complement h domain) (conj h loss (conj h turn play)))
  refine ⟨q,cq,?_⟩
  intro B j F G m n r rr
  let c : Context M := ⟨B,j,r,r,rr,rr⟩
  have s := t c (zero h)
  change eval B (j.i q) r r (j.i M.empty) ↔ ¬eval B (j.i u) r r (j.i M.empty) ∨
    ((eval B (j.i p) (g c (zero h)) r (j.i M.empty) ↔ (!side) = true) ∧
      (onBit B (f c (zero h)) (Bad.up j (zero h)) ↔ side = true) ∧
        Game.follows j.outside (j.i W) (j.i E) (f c (zero h)) (g c (zero h)) side) at s
  rw [j.empty,← (Bad.starts j).1,df c F m,dg c G n] at s
  refine s.trans ⟨?_,?_⟩
  · exact fun v a => ⟨a,v.resolve_left (fun b => b a)⟩
  intro v
  by_cases a : event B (j.i u) r
  · exact .inr (v a).2
  · exact .inl a

end LiftPlay

end Brief824.Degree
