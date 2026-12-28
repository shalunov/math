import GateColumns1634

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
variable (p : GateFrame M a b Y)

def Wire (P i n x : ZFSet.{u}) := pair (pair i n) x ∈ P
def UsedWire (P x : ZFSet.{u}) := ∃ i ∈ omega, ∃ n ∈ omega, Wire P i n x

def InputWires (M P J : ZFSet.{u}) := relation omega omega (fun x k =>
  ∃ i ∈ omega, ∃ n ∈ omega, ∃ L ∈ M, Wire P i n x ∧ pair i L ∈ J ∧ pair n k ∈ L)

def GateWires (M P I : ZFSet.{u}) := relation omega omega (fun x y =>
  (x = ∅ ∧ ∃ i ∈ omega, Wire P i ∅ y) ∨
  ∃ i ∈ omega, ∃ n ∈ omega, ∃ k ∈ omega, ∃ W ∈ M,
    Wire P i n x ∧ Wire P i k y ∧ pair i W ∈ I ∧ pair n k ∈ W)

include U p in
theorem input_wires (jm : J ∈ M) : InputWires M p.ptr J ∈ p.V := by
  have v := (two jm p.pm).cons p.wm
  have w := (v.cons p.wm).cons p.wm
  exact (p.mat.2 _).mpr ⟨relation_mem U p.wm p.wm v (by unfold Wire; space_def U w),
    by intro x m; unfold InputWires relation at m; exact (mem_sep.mp m).1⟩

include U p in
theorem gate_wires (im : I ∈ M) : GateWires M p.ptr I ∈ p.V := by
  have v := ((two im p.pm).cons p.wm).cons (U.down p.wm omega_zero)
  have w := (v.cons p.wm).cons p.wm
  exact (p.mat.2 _).mpr ⟨relation_mem U p.wm p.wm v (by unfold Wire; space_def U w),
    by intro x m; unfold GateWires relation at m; exact (mem_sep.mp m).1⟩

namespace GateFrame
theorem slot (i' : i ∈ omega) (m : n ∈ omega) : ∃ x ∈ omega, Wire p.ptr i n x := by
  obtain ⟨x,l,_⟩ := p.addr.1.2 _ (pair_mem_prod.mpr ⟨i',m⟩)
  exact ⟨_,(pair_mem_prod.mp (p.addr.1.1 l)).2,l⟩

theorem input {P} (e : IsFunc omega P J) (l : pair i L ∈ J) (lm : L ∈ M)
    (t : Wire p.ptr i n x) (u : k ∈ omega) :
    pair x k ∈ InputWires M p.ptr J ↔ pair n k ∈ L := by
  obtain ⟨a,b⟩ := pair_mem_prod.mp (p.addr.1.1 t)
  obtain ⟨c,d⟩ := pair_mem_prod.mp a
  refine ⟨?_,fun j => rel_mem.mpr ⟨b,u,_,c,_,d,_,lm,t,l,j⟩⟩
  intro j
  obtain ⟨_,_,_,_,_,_,_,_,r,m,n⟩ := rel_mem.mp j
  obtain ⟨rfl,rfl⟩ := pair_inj.mp (p.addr.2 _ _ _ t r)
  exact func_single e m l ▸ n

theorem no_input (m : ¬ UsedWire p.ptr x) : pair x y ∉ InputWires M p.ptr J := by
  intro t
  obtain ⟨_,_,_,i,_,n,_,_,e,_⟩ := rel_mem.mp t
  exact m ⟨_,i,_,n,e⟩

theorem root_free : ¬ UsedWire p.ptr ∅ := fun ⟨_,_,_,_,e⟩ => p.reserved _ e

theorem link (e : IsFunc omega p.V I) (l : pair i W ∈ I) (wm : W ∈ M)
    (t : Wire p.ptr i n x) (u : y ∈ omega) :
    pair x y ∈ GateWires M p.ptr I ↔ ∃ j ∈ omega, Wire p.ptr i j y ∧ pair n j ∈ W := by
  obtain ⟨a,b⟩ := pair_mem_prod.mp (p.addr.1.1 t)
  obtain ⟨c,d⟩ := pair_mem_prod.mp a
  refine ⟨?_,fun ⟨_,j,m,k⟩ => rel_mem.mpr ⟨b,u,.inr ⟨_,c,_,d,_,j,_,wm,t,m,l,k⟩⟩⟩
  intro j
  obtain ⟨_,_,⟨rfl,_⟩|⟨_,_,_,_,_,k,_,_,r,y,m,n⟩⟩ := rel_mem.mp j
  · exact (p.reserved _ t).elim
  obtain ⟨rfl,rfl⟩ := pair_inj.mp (p.addr.2 _ _ _ t r)
  exact ⟨_,k,y,func_single e m l ▸ n⟩

theorem outer_link (m : ¬ UsedWire p.ptr x) (n : x ∈ omega) (u : y ∈ omega) :
    pair x y ∈ GateWires M p.ptr I ↔ x = ∅ ∧ ∃ i ∈ omega, Wire p.ptr i ∅ y := by
  refine ⟨fun h => ?_,fun h => rel_mem.mpr ⟨n,u,.inl h⟩⟩
  rcases (rel_mem.mp h).2.2 with h|⟨_,i,_,k,_,_,_,_,a,_⟩
  · exact h
  exact (m ⟨_,i,_,k,a⟩).elim
end GateFrame

end IU1634.Internal
