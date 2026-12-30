import RelayCopiedAttemptProviderNative
import WeftElementary

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.InternalTree.SyntaxAll
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

/-- An elementary chart at an actual stage, reading the prescribed graph
at the root along every original arrow from the root. -/
def CopyPosition (M : ZFCModel.{0}) (L O J π Q i c : M.obj) :=
  M.mem i M.omega ∧ TreeStep M O M.empty i ∧ Elementary M (M.app L i) Q c ∧
    ∀ f x, StageArrow M J M.empty i f → M.mem x (M.app L M.empty) →
      M.atPair π x (M.app c (M.app f x))

private def CopyPositionTest (M : ZFCModel.{0}) (w z L O J π Q A t : M.obj) :=
  ∃ i c X, t = M.ordered i c ∧ M.mem i w ∧ TreeStep M O z i ∧
    M.atPair L i X ∧ internalElementary M w X Q c ∧
    ∀ f x y a, StageArrow M J z i f → M.mem x A →
      M.atPair f x y → M.atPair c y a → M.atPair π x a

private theorem copy_position_form (w z L O J π Q A t : Nat) :
    Uniform (fun M s => CopyPositionTest M (s w) (s z) (s L) (s O) (s J) (s π) (s Q) (s A) (s t)) := by
  unfold CopyPositionTest TreeStep StageArrow
  repeat first | apply elementary_form | apply SyntaxAll.entryF | apply pairF | apply memF | apply eqF | apply con | apply dis | apply toF | apply allF | apply exF

theorem actual_elementary_copy_positions {L O J π Q A U F : M.obj}
    (orig : OriginalTreeDiagram M L O J F)
    (lm : M.Map L M.omega U) (bd : ∀ i, M.mem i M.omega → M.sub (M.app L i) A) :
    ∃ D V, (∀ t, M.mem t D ↔ ∃ i c, t = M.ordered i c ∧ CopyPosition M L O J π Q i c) ∧
      ∀ i c, CopyPosition M L O J π Q i c → M.mem c V := by
  obtain ⟨Z,zz⟩ := M.cartesian A Q
  obtain ⟨W,ww⟩ := M.cartesian M.omega (M.power Z)
  have bounded i c (p : CopyPosition M L O J π Q i c) : M.mem c (M.power Z) := by
    apply (M.laws.power_spec _ _).mpr
    intro t tc
    obtain ⟨x,xx,rfl⟩ := p.2.2.1.1.1 _ tc
    exact (zz _).mpr ⟨_,_,bd _ p.1 _ xx,(p.2.2.1.1.2 _ xx).1,rfl⟩
  obtain ⟨D,r⟩ := M.cut W (push M.omega (push M.empty (push L (push O
    (push J (push π (push Q (M.env (M.app L M.empty)))))))))
    (fun s => CopyPositionTest M (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 0))
    (by
      obtain ⟨φ,a⟩ := copy_position_form 1 2 3 4 5 6 7 8 0
      exact ⟨φ,a M⟩)
  change ∀ t, M.mem t D ↔ M.mem t W ∧
    CopyPositionTest M M.omega M.empty L O J π Q (M.app L M.empty) t at r
  refine ⟨D,_,?_,bounded⟩
  intro t
  rw [r]
  constructor
  · rintro ⟨_,i,c,X,eq,iw,zi,ix,el,root⟩
    rw [← map_at lm ix,elementary_code] at el
    refine ⟨i,c,eq,iw,zi,el,?_⟩
    intro f x ff xx
    have fx := (orig.admissible _ _ _ M.laws.infinity.1.1 iw zi ff).1.2 _ xx
    exact root _ _ _ _ ff xx fx.2 (el.1.2 _ fx.1).2
  · rintro ⟨i,c,eq,p⟩
    obtain ⟨iw,zi,el,root⟩ := p
    refine ⟨(ww _).mpr ⟨i,c,iw,bounded _ _ ⟨iw,zi,el,root⟩,eq⟩,
      i,c,_,eq,iw,zi,(lm.2 _ iw).2,elementary_code.mpr el,?_⟩
    intro f x y a ff xx xy ya
    have fe := orig.admissible _ _ _ M.laws.infinity.1.1 iw zi ff
    rw [← map_at el.1 ya,← map_at fe.1 xy]
    exact root _ _ ff xx

theorem actual_copy_start {L O J π Q F : M.obj}
    (orig : OriginalTreeDiagram M L O J F)
    (root : Elementary M (M.app L M.empty) Q π) :
    CopyPosition M L O J π Q M.empty π := by
  have zw := M.laws.infinity.1.1
  refine ⟨zw,.inl rfl,root,?_⟩
  intro f x ff xx
  have fe := orig.admissible _ _ _ zw zw (.inl rfl) ff
  have co := orig.cocycle _ _ _ _ _ _ zw zw zw (.inl rfl) (.inl rfl) ff ff ff _ xx
  rw [← fe.2.1 _ _ xx (fe.1.2 _ xx).1 co]
  exact (root.1.2 _ xx).2

/-- Only one original arrow has to be checked at the new stage. -/
theorem actual_copy_next {L O J π Q F i c j b f : M.obj}
    (orig : OriginalTreeDiagram M L O J F)
    (trans : ∀ i j k, M.atPair O i j → M.atPair O j k → M.atPair O i k)
    (old : CopyPosition M L O J π Q i c)
    (jw : M.mem j M.omega) (ij : M.atPair O i j) (ff : StageArrow M J i j f)
    (el : Elementary M (M.app L j) Q b)
    (square : ∀ x, M.mem x (M.app L i) → M.app b (M.app f x) = M.app c x) :
    CopyPosition M L O J π Q j b := by
  have step : M.atPair O M.empty j := old.2.1.elim
    (fun e => e.symm ▸ ij) (fun zi => trans _ _ _ zi ij)
  refine ⟨jw,.inr step,el,?_⟩
  intro g x gg xx
  obtain ⟨h,hh⟩ := orig.arrow _ _ M.laws.infinity.1.1 old.1 old.2.1
  have hx := (orig.admissible _ _ _ M.laws.infinity.1.1 old.1 old.2.1 hh).1.2 _ xx
  rw [orig.cocycle _ _ _ _ _ _ M.laws.infinity.1.1 old.1 jw old.2.1 (.inr ij) hh ff gg _ xx,
    square _ hx.1]
  exact old.2.2.2 _ _ hh xx

end IU13B2.Dyadic.InternalTree.Loom
