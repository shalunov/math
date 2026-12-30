import IU13BNativeRule5FrozenCompiler
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock.Rule5.Scope
open HistoryMark _root_.IU13B1.RankClock.Rule5.Frame
variable {V : ZFCModel.{0}}

/-- Compile the FiniteMove marker itself. Its left operand is the reserved
packet address z. The right operand is the variable address for slot zero.
There is no residual hypothesis about a preselected leaf's parser rows. -/
theorem frozen_node_code
    {P Raw Var F EL ER ML MR Mk Fl Fr Bdy z j : V.obj}
    (sy : Syntax V P Raw) (free : RawFree V Raw Var F)
    (rd : RawDecoders V Raw EL ER ML MR Mk Fl Fr Bdy)
    (zw : V.mem z V.omega) (jw : V.mem j V.omega)
    (reserved : ∀ i, ¬ V.atPair Var z i) (slot : ∀ i, V.atPair Var j i ↔ i = V.empty) :
    ∃ c, V.mem c Raw ∧
      (∀ i, V.atPair F c i → i = V.empty) ∧
      (∀ i, ¬ V.atPair Fl c i) ∧ (∀ i, ¬ V.atPair Bdy c i) ∧
      (∀ i, ¬ V.atPair EL c i) ∧ (∀ i, ¬ V.atPair Mk c i) ∧
      (∀ i, V.atPair ML c i ↔ i = z) ∧ (∀ i, V.atPair MR c i ↔ i = j) := by
  obtain ⟨k,ki⟩ := identity_exists V
  obtain ⟨e,p⟩ := blank sy ki
  obtain ⟨a,r,_,row⟩ := Frame.append sy ki p (tag_nat V 2) (tag_nat V 3) zw jw
    (literal_masks V).2.2.1 (fun h => (absurd (tag_inj h) (by decide)))
    (fun h => (small_tag (by decide) h).elim) (fun h => (small_tag (by decide) h).elim)
  have cr := root sy ki r V.laws.infinity.1.1
  have fs := slot_atom free cr false (a:=z) (b:=j) row
  obtain ⟨el,_,ml,mr,mk,fl,_,bd⟩ := rd
  refine ⟨_,cr,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i h
    exact (fs _ (frozen_target free h) h).elim (fun u => (reserved _ u).elim) (slot _).mp
  · intro i h
    obtain ⟨b,_,l⟩ := root_child_iff.mp ((fl.2 _ _ cr (frozen_target fl h)).mp h)
    simp [row _ _,Bit,tag_eq] at l
  · intro i h
    obtain ⟨b,_,l⟩ := root_child_iff.mp ((bd.2 _ _ cr (frozen_target bd h)).mp h)
    simp [row _ _,Bit,tag_eq] at l
  · intro i h
    have l := root_operand_iff.mp ((el.2 _ _ cr (frozen_target el h)).mp h)
    simp [row _ _,Bit,tag_eq] at l
  · intro i h
    have l := root_operand_iff.mp ((mk.2 _ _ cr (frozen_target mk h)).mp h)
    simp [row _ _,Bit,tag_eq] at l
  · intro i
    constructor
    · intro h
      have l := root_operand_iff.mp ((ml.2 _ _ cr (frozen_target ml h)).mp h)
      simpa [row _ _,Bit,tag_eq] using l
    · rintro rfl
      exact (ml.2 _ _ cr zw).mpr (root_operand_iff.mpr ((row _ _).mpr (.inl ⟨rfl,rfl⟩)))
  · intro i
    constructor
    · intro h
      have l := root_operand_iff.mp ((mr.2 _ _ cr (frozen_target mr h)).mp h)
      simpa [row _ _,Bit,tag_eq] using l
    · rintro rfl
      exact (mr.2 _ _ cr jw).mpr (root_operand_iff.mpr ((row _ _).mpr (.inr ⟨rfl,rfl⟩)))

end IU13B1.RankClock.Rule5.Scope
