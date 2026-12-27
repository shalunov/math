import LiftDefeatPlays824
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

include h
theorem follows_family (w : works M W) (E : M.obj) (side : Bool) :
    coded (fun (c : Context M) _ =>
      Game.follows c.j.outside (c.j.i W) (c.j.i E) c.y c.x side) := by
  have x := requirements h (left_code h) (Game.bit_in h W true) (Game.bit_in h W false)
  have y := requirements h (right_code h) (Game.answer_in h W E side true)
    (Game.answer_in h W E side false)
  refine recode (every h (disj h (complement h x) y) (all_rel h)) ?_
  intro c _
  rw [← respects_iff c.j.outside (upward c.j w) c.rx,respects_up]
  apply forall_congr'
  intro v
  rw [true_implies, signs_iff (Game.bit h W),
      signs_iff (Game.answer h W E side)]
  exact ⟨fun u t => u.resolve_left (fun g => g t),fun d => Classical.or_iff_not_imp_left.mpr (fun e => d (Classical.byContradiction e))⟩

def readsName (k : M.obj) (F : Output M) :=
  ∀ (c : Context M) (f : c.B.obj), represented c.B (c.j.i k) f →
    ∀ i, F c i = c.B.app f c.x

theorem make_output (ck : code M k) :
    ∃ f : Output M, produces f ∧ encoded h f ∧ readsName k f := by
  let X : Output M := fun c _ => c.x
  have rx : produces X := fun c _ => c.rx
  have l : encoded h X := repeated h (left_code h)
  let A := fun (c : Context M) (i : O M) => eval c.B (c.j.i k) c.x c.x (num c i).val
  have v : coded A := substitute h rx rx l l (given h ck)
  obtain ⟨f,r,b,e⟩ := realize_matrix h (repeated h v)
  refine ⟨f,r,b,?_⟩
  intro c F t i
  refine c.j.outside.bit_ext (r c i) (ZF.real_image t c.rx) ?_
  intro n nn
  obtain ⟨m,nm,rfl⟩ := c.j.nat_back nn
  exact (e c i ⟨m,nm⟩).symm.trans ((mat_ok h (fun a _ => A a) c i ⟨m,nm⟩).trans
    (t.2.2 _ _ c.rx ((c.j.nat_iff _).mpr nm)).symm)

theorem signed {P : Family M} (a : coded P) (s : Bool) : coded (fun c i => (P c i ↔ s = true)) := by
  cases s
  · exact recode (complement h a) fun _ _ => by simp
  · exact recode a fun _ _ => by simp

end LiftPlay

end Brief824.Degree
