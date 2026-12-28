import CanvasAdvance1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Canvas
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
namespace Target
open IU1634.Native.Canvas.System
variable {a : Target V} {g : System V} {M : V.obj}

def Line (V : ZFCModel.{0}) (p q : V.obj) := Strong V p q ∨ Strong V q p

theorem path (s : a.Ready g) : ∃ A, (V.AtMost A V.omega ∧ (∀ p, V.mem p A → ∃ x, a.step g x p) ∧
     (∀ p q, V.mem p A → V.mem q A → Line V p q) ∧
     ∀ x t, a.step g x t → (∀ p, V.mem p A → ¬V.mem x (vertices V p) ∧ Strong V t p) → V.mem t A) := by
  obtain ⟨Y,y⟩ := V.cartesian a.D g.X
  obtain ⟨L,l⟩ := V.defineSet Y (fun t => a.step g (π₀ V t) (π₁ V t))
    (a.stepDP g (fieldDF V false (DF.input _)) (fieldDF V true (DF.input _)))
  let R := fun t u => π₀ V t ≠ π₀ V u ∧ Line V (π₁ V t) (π₁ V u)
  have r : Bin V R := by
    have i := fieldDF V true (DF.here (singleC V)).up
    have j := fieldDF V true (DF.here (bindC (singleC V)))
    exact (DP.eq (fieldDF V false (DF.here _).up) (fieldDF V false (DF.here _))).neg.both
      ((strongDP V i j).either (strongDP V j i))
  obtain ⟨S,u,v,m⟩ := maximal L r (fun _ _ _ _ h => ⟨Ne.symm h.1,Or.symm h.2⟩)
  have parts (t) (h : V.mem t S) := ((l _).mp (u _ h)).2
  obtain ⟨U,d⟩ := V.defineRel S a.D (fun t i => i = π₀ V t)
    (DP.eq (DF.here _) (fieldDF V false (DF.here _).up))
  have n : V.AtMost S a.D := by
    apply disjoint_codes d (fun _ h => ⟨_,(parts _ h).1,rfl⟩)
    intro t w _ i j _ x y
    exact Classical.byContradiction fun ne => (v t w i j ne).1 (x.symm.trans y)
  obtain ⟨A,r,b⟩ := image_sub (fieldDF V true) S g.X
    (fun _ h => (g.tiles _).mpr (parts _ h).2.1.1)
  have hit (t) (h : V.mem t S) := (r _).mpr ⟨_,h,rfl⟩
  refine ⟨A,IU16410.ZFCModel.trans (IU16410.ZFCModel.trans b n) s.vertices.2,?_,?_,?_⟩
  · intro p hp
    obtain ⟨_,i,rfl⟩ := (r _).mp hp
    exact ⟨_,parts _ i⟩
  · intro p q hp hq
    obtain ⟨i,h,rfl⟩ := (r _).mp hp
    obtain ⟨j,k,rfl⟩ := (r _).mp hq
    by_cases e : i = j
    · subst i; exact .inl (Canvas.refl _ _)
    exact (v _ _ h k e).2
  intro x t e f
  apply (r _).mpr
  refine ⟨V.ordered x t,m _ ?_ ?_,π₁_pair _ _ _⟩
  · apply (l _).mpr
    rw [π₀_pair,π₁_pair]
    exact ⟨(y _).mpr ⟨_,_,e.1,(g.tiles _).mpr e.2.1.1,rfl⟩,e⟩
  intro w hw
  have j := parts _ hw
  obtain ⟨no,l⟩ := f _ (hit _ hw)
  unfold R
  rw [π₀_pair,π₁_pair]
  refine ⟨?_,.inl l⟩
  rintro rfl
  exact no (j.2.2.2.2 _ j.1 ((V.mem_succ _ _).mpr (.inr rfl)))
end Target
end Canvas
end
end IU1634.Native
