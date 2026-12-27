import PositiveSelection824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative Game
variable {C Q V S T p d f W E : M.obj}
def lossSet (W E p d f : M.obj) (side : Bool) (r : M.obj) :=
  ∃ x, real M x ∧ defeat h W E p d x r (M.app f r) side

theorem loss_code {c : M.obj} {side : Bool} (m : testCode h W E p d f side c) :
    ∃ q, code M q ∧ ∀ x r, real M x → real M r →
      (I M q x r ↔ defeat h W E p d x r (M.app f r) side) := by
  obtain ⟨q,b,e⟩ := compile h (stored_decode h m.1.1.1) m.1.1.2
  exact ⟨q,b,fun _ _ rx rr => ((e _ _ rx rr).2 (zero h)).symm.trans (m.2 _ _ rx rr)⟩

theorem positive_of_selection {side : Bool}
    (a : selectsOn M (fun x r => defeat h W E p d x r (M.app f r) side)) :
    positive M (lossSet h W E p d f side) := by
  obtain ⟨q,g,v,m,t⟩ := a
  exact fun k => v.2 (null_sub k (fun _ rr u => ⟨_,Word.image m.1 rr,t _ rr u⟩))

def counterValues (Q V S T W E p d f : M.obj) (side : Bool) :=
  ∃ c q, testCode h W E p d f side c ∧ code M q ∧
    (∀ x r, real M x → real M r → (I M q x r ↔ defeat h W E p d x r (M.app f r) side)) ∧
    (∀ g, namesReal M Q T g →
      (possible h Q V q S ↔ selectsOn M (fun x r => defeat h W E p d x r (M.app g r) side))) ∧
    (possible h Q V q S → positive M (lossSet h W E p d f side)) ∧
    (counter h W E p d f side ↔ ∃ r, real M r ∧ lossSet h W E p d f side r)

theorem counter_values (z : choice M) (wo : ∀ D, ∃ L, wellOrder M D L)
    (t : classes M C Q V) (b : randomName M Q S)
    (a : namesReal M Q T f) {side : Bool} {c : M.obj} (m : testCode h W E p d f side c) :
    counterValues h Q V S T W E p d f side := by
  obtain ⟨q,r,u⟩ := loss_code h m
  have e := fun g (v : namesReal M Q T g) =>
    stable_selection h z wo t r b a v (fun x y s => defeat h W E p d x y s side) u
  refine ⟨c,q,m,r,u,e,fun v => positive_of_selection h ((e _ a).mp v),?_⟩
  exact ⟨fun ⟨x,y,rx,ry,k⟩ => ⟨y,ry,x,rx,k⟩,fun ⟨y,ry,x,rx,k⟩ => ⟨x,y,rx,ry,k⟩⟩

def selectedOn (W E p d f : M.obj) (r : M.obj) :=
  I M d r r → ∃ (side : Bool) (U : M.obj),
    (onBit M (M.app f r) (zero h) ↔ side = true) ∧
    strategy M U ∧ describes h W (M.app f r) U ∧ wins M E p r U side

theorem bad_parameter (w : works M W) (mf : codedMap M f) {r : M.obj} (rr : real M r) :
    ¬selectedOn h W E p d f r ↔ ∃ side, lossSet h W E p d f side r := by
  constructor
  · intro n
    apply Classical.byContradiction
    intro v
    apply n
    intro a
    obtain ⟨U,u,l⟩ := as_strategy h w (Word.image mf.1 rr)
    obtain ⟨s,e⟩ : ∃ side : Bool, onBit M (M.app f r) (zero h) ↔ side = true := by
      by_cases m : onBit M (M.app f r) (zero h)
      · exact ⟨true,iff_of_true m rfl⟩
      · exact ⟨false,iff_of_false m Bool.false_ne_true⟩
    refine ⟨s,U,e,u,l,?_⟩
    intro x rx g
    have y : ¬(I M p x r ↔ (!s) = true) :=
      fun k => v ⟨s,x,rx,a,k,e,(ordinary_play h w u l rx).mpr g⟩
    cases s <;> simp_all
  · rintro ⟨s,x,rx,a,k,e,g⟩ v
    obtain ⟨b,U,o,u,l,y⟩ := v a
    have eq : s = b := by
      have j := e.symm.trans o
      cases s <;> cases b <;> simp_all
    subst b
    have m := (y x rx ((ordinary_play h w u l rx).mp g)).symm.trans k
    cases s <;> simp at m

theorem positive_failure (z : choice M) (w : works M W) (mf : codedMap M f) :
    positive M (fun r => ¬selectedOn h W E p d f r) ↔
     ∃ side, positive M (lossSet h W E p d f side) := by
  constructor
  · intro u
    apply Classical.byContradiction
    intro n
    have a (s) : coinNull M (lossSet h W E p d f s) :=
      Classical.byContradiction fun v => n ⟨s,v⟩
    apply u
    refine null_sub (null_union h z (a true) (a false)) ?_
    intro r rr e
    obtain ⟨s,b⟩ := (bad_parameter h w mf rr).mp e
    cases s
    · exact .inr b
    · exact .inl b
  · rintro ⟨s,a⟩ n
    exact a (null_sub n fun _ rr b => (bad_parameter h w mf rr).mpr ⟨s,b⟩)
end Brief824.Degree
