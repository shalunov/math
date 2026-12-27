import AbsoluteGraphs16410

/-! Absolute totalized projections, evaluation and assignment shift on a
transitive domain. Non-pairs and non-functional fibers use the original
default empty value. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
noncomputable section
namespace IU16410.Construct.Readback
open ZFCModel Stage
variable {M : ZFCModel.{0}} {D : M.obj → Prop} {x y z f s : M.obj}

theorem World.partIn (h : World M D) (a : D x) (b : Bool) : D (part M b x) := by
  by_cases p : ∃ u v, x = M.ordered u v
  · obtain ⟨u,v,rfl⟩ := p
    rw [part_ok]
    split
    · exact (h.ordParts a).1
    exact (h.ordParts a).2
  unfold part
  rw [dite_eq_right p]
  exact h.zero

theorem World.evIn (h : World M D) (a : D f) (i : M.obj) : D (M.ev f i) := by
  unfold ZFCModel.ev
  split
  · rename_i p
    exact h.right a (Classical.choose_spec p).1
  exact h.zero

theorem World.valIn (h : World M D) (a : D s) (t : D x) : D (val M s x) := by
  unfold val
  split
  · exact h.evIn a _
  exact h.partIn t _

namespace U

theorem projection (b : Bool) (z i : Nat) : U (fun M _ s => s z=part M b (s i)) := by
  have t : U (fun M D s =>
      (∃ x, D x ∧ ∃ y, D y ∧ s i=M.ordered x y ∧ s z=if b then x else y) ∨
      ((¬ ∃ x, D x ∧ ∃ y, D y ∧ s i=M.ordered x y) ∧ s z=M.empty)) := by
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    all_goals
      repeat first | apply U.eq | apply U.ordered | apply U.zero | apply U.some
                   | apply U.neg | apply U.either | apply U.both
  apply t.congr
  intro M D h s hs
  by_cases p : ∃ x y, s i=M.ordered x y
  · obtain ⟨x,y,a⟩ := p
    have m := h.ordParts (show D (M.ordered x y) from a ▸ hs i)
    constructor
    · rintro (⟨u,_,v,_,q,b'⟩|⟨n,_⟩)
      · rw [q,part_ok,b']
      exact (n ⟨x,m.1,y,m.2,a⟩).elim
    intro g
    exact .inl ⟨x,m.1,y,m.2,a,by rw [g,a,part_ok]⟩
  unfold part
  rw [dite_eq_right p]
  constructor
  · rintro (⟨x,_,y,_,q,_⟩|⟨_,r⟩)
    · exact (p ⟨x,y,q⟩).elim
    exact r
  exact fun u => .inr ⟨fun ⟨x,_,y,_,q⟩ => p ⟨x,y,q⟩,u⟩

theorem atUnique (f i z : Nat) : U (fun M _ s => M.uniqueAt (s f) (s i) (s z)) := by
  unfold uniqueAt
  apply U.both
  · apply U.atp
  apply U.allAt
  apply U.eq

theorem ev (z f i : Nat) : U (fun M _ s => s z=M.ev (s f) (s i)) := by
  have t : U (fun M D s =>
      M.uniqueAt (s f) (s i) (s z) ∨
      ((¬ ∃ x, D x ∧ M.uniqueAt (s f) (s i) x) ∧ s z=M.empty)) := by
    apply U.either (U.atUnique _ _ _); apply U.both
    · apply U.neg; apply U.some; apply U.atUnique
    apply U.zero
  apply t.congr
  intro M D h s hs
  unfold ZFCModel.ev
  split
  · rename_i p
    have m := Classical.choose_spec p
    exact ⟨fun a => a.elim (fun b => m.2 _ b.1)
      (fun b => (b.1 ⟨_,h.right (hs f) m.1,m⟩).elim),fun e => .inl (e.symm ▸ m)⟩
  rename_i p
  exact ⟨fun a => a.elim (fun b => (p ⟨_,b⟩).elim) And.right,
    fun e => .inr ⟨fun ⟨x,_,q⟩ => p ⟨x,q⟩,e⟩⟩

theorem valG (z f i : Nat) : U (fun M _ s => s z=val M (s f) (s i)) := by
  have t : U (fun M D s => ∃ x, D x ∧ ∃ y, D y ∧
      x=part M true (s i) ∧ y=part M false (s i) ∧
      ((x=M.empty ∧ s z=M.ev (s f) y) ∨ (¬x=M.empty ∧ s z=y))) := by
    apply U.some; apply U.some; apply U.both; apply U.projection
    apply U.both; apply U.projection
    apply U.either
    · apply U.both; apply U.zero; apply U.ev
    apply U.both; apply U.neg; apply U.zero; apply U.eq
  apply t.congr
  intro M D h s hs
  constructor
  · rintro ⟨_,_,_,_,rfl,rfl,(⟨m,t⟩|⟨m,t⟩)⟩ <;> simp only [val,m,ite_true,ite_false,t]
  intro a
  refine ⟨_,h.partIn (hs i) true,_,h.partIn (hs i) false,rfl,rfl,?_⟩
  by_cases c : part M true (s i)=M.empty
  · exact .inl ⟨c,by rw [a,val,ite_eq_left c]⟩
  exact .inr ⟨c,by rw [a,val,ite_eq_right c]⟩

theorem shiftG (i j : Nat) : U (fun M _ s => shift M (s i) (s j)) := by
  have t : U (fun M D s => ∀ n, M.mem n M.omega →
      ∃ x, D x ∧ ∃ y, D y ∧ x=M.succ n ∧ y=M.ev (s j) x ∧ y=M.ev (s i) n) := by
    apply U.allNat; apply U.some; apply U.some
    apply U.both; apply U.succ; apply U.both <;> apply U.ev
  apply t.congr
  intro M D h s hs
  constructor
  · intro a n m
    obtain ⟨_,_,_,_,rfl,rfl,e⟩ := a n m
    exact e
  intro a n m
  exact ⟨_,h.down h.nat (M.laws.infinity.1.2 _ m),_,h.evIn (hs j) _,rfl,rfl,a n m⟩

end U
end IU16410.Construct.Readback
