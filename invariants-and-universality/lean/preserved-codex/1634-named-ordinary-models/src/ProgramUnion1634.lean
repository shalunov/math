import WireAnswer1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (U : Space M) {X Y Z W D A B E P G K F S H I L R J Q V T C O a b c n i j k m x y z w : ZFSet.{u}}

variable {p : GateFrame M a b Y} (d : GateRows p Z S I J K H)

def NorSet (Y Z S A : ZFSet.{u}) :=
  ∀ x ∈ Y, ∀ y ∈ Y, pair x y ∈ A ↔ ¬ ∃ i ∈ omega, ∃ B ∈ Z, pair i B ∈ S ∧ pair x y ∈ B

include U d in
theorem GateRows.solve (y' : Below M Y b) (am : A ∈ M) (k : NorSet Y Z S A) :
    Evaluates Y (GateWires M p.ptr I) (InputWires M p.ptr J) (InputWires M p.ptr K) A := by
  intro x i y j
  obtain ⟨G,m,f,l⟩ := d.evaluations U y' i j
  obtain ⟨D,o,r,q,e⟩ := wire_answer U p m f am i j
  refine ⟨D,o,?_,r⟩
  intro n t
  by_cases h : UsedWire p.ptr n
  · obtain ⟨i,i',_,_,g⟩ := h
    obtain ⟨_,_,_,_,_,w,l,k,_,m,a,_⟩ := l i i'
    exact inner_gate U p g d.fi w l k d.fj d.fk a (fun _ _ t => e _ _ _ _ t m)
  have edge (u) (z : u ∈ omega) :
      ((pair n u ∈ GateWires M p.ptr I ∧ u ∈ D) ∨
        (pair n u ∈ InputWires M p.ptr J ∧ u ∈ x) ∨ (pair n u ∈ InputWires M p.ptr K ∧ u ∈ y))
      ↔ (n = ∅ ∧ (∃ i ∈ omega, Wire p.ptr i ∅ u) ∧ u ∈ D) := by
    rw [p.outer_link h t z]
    simp only [p.no_input (J := J) (y := u) h,p.no_input (J := K) (y := u) h,
      false_and,or_false,and_assoc]
  refine Iff.trans ?_ (not_congr (exists_congr (fun u => and_congr_right (fun z => (edge u z).symm))))
  by_cases a : n = ∅
  · subst n
    rw [r,k _ i _ j]
    apply not_congr
    constructor
    · rintro ⟨_,a,_,_,b,u⟩
      obtain ⟨_,_,_,_,_,_,_,_,m,v,_,c⟩ := l _ a
      obtain rfl := func_single d.seq b m
      obtain ⟨_,z,w⟩ := p.slot a omega_zero
      exact ⟨_,z,rfl,⟨_,a,w⟩,(e _ _ _ _ w v).mpr (c.mpr u)⟩
    rintro ⟨_,_,_,⟨_,a,w⟩,u⟩
    obtain ⟨_,_,_,_,_,_,_,_,m,v,_,c⟩ := l _ a
    exact ⟨_,a,_,(pair_mem_prod.mp (d.seq.1 m)).2,m,c.mp ((e _ _ _ _ w v).mp u)⟩
  exact iff_of_true (q _ t h a) (fun ⟨_,_,u,_⟩ => a u)

include U d in
theorem GateRows.combine (y' : Below M Y b) (am : A ∈ M) (k : NorSet Y Z S A) :
    Programmed a Y p.V p.T A := by
  obtain ⟨_,m,o⟩ := d.grade U
  exact ⟨_,gate_wires U p d.mi,_,input_wires U p d.mj,_,input_wires U p d.mkMem,_,m,o,
    d.solve U y' am k⟩

end IU1634.Internal
