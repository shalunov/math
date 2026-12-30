import SharpActualEMClassSlotsNames
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {I : V.obj → Prop} {x y : V.obj}

theorem SharpActualInnerZF.emClassTransitive (zf : SharpActualInnerZF V I) : emClassTrans V I :=
  fun x hx y => zf.transitive x y hx

namespace emClassName

theorem zero (zf : SharpActualInnerZF V I) : emClassName V I V.empty := by
  apply ofMembership zf.emClassTransitive zf.zero
  exact ⟨.bot,fun s _ => iff_of_false id (V.laws.empty_spec (s 0))⟩

theorem pair (zf : SharpActualInnerZF V I) (hx : emClassName V I x) (hy : emClassName V I y) :
    emClassName V I (V.pair x y) :=
  ofMembership zf.emClassTransitive (zf.pair _ _ hx.1 hy.1)
    ((hx.2.either hy.2).congr (fun _ _ => (V.laws.pair_spec _ _ _).symm))

theorem union (zf : SharpActualInnerZF V I) (hx : emClassName V I x) :
    emClassName V I (V.sUnion x) := by
  have d : emClassGD V I (fun s => ∃ u, I u ∧ u = x ∧ ∃ z, V.mem z u ∧ V.mem (s 0) z) := by
    apply emClassGD.some
    apply emClassGD.both hx.2
    apply emClassGD.someMem zf.emClassTransitive
    exact emClassGD.atom _ _ 2 0
  apply ofMembership zf.emClassTransitive (zf.union _ hx.1)
  apply d.congr
  intro s _
  rw [V.laws.union_spec]
  exact ⟨fun ⟨_,_,eq,h⟩ => eq ▸ h,fun h => ⟨x,hx.1,rfl,h⟩⟩

theorem tag (zf : SharpActualInnerZF V I) (n : Nat) : emClassName V I (sharpTag V n) := by
  induction n with
  | zero => exact zero zf
  | succ n ih => exact union zf (pair zf ih (pair zf ih ih))

private theorem succEq (zf : SharpActualInnerZF V I) (i j : Nat) :
    emClassGD V I (fun s => s i = V.succ (s j)) := by
  have d : emClassGD V I (fun s => ∀ z, I z →
      (V.mem z (s i) ↔ V.mem z (s j) ∨ z = s j)) := by
    apply emClassGD.every
    exact (emClassGD.atom V I 0 (i+1)).iff
      ((emClassGD.atom V I 0 (j+1)).either (emClassGD.equal V I 0 (j+1)))
  apply d.congr
  intro s hs
  have sj := zf.union _ (zf.pair _ _ (hs j) (zf.pair _ _ (hs j) (hs j)))
  constructor
  · intro h
    apply V.laws.ext
    intro z
    exact ⟨fun zi => (V.mem_succ _ _).mpr ((h _ (zf.transitive _ _ (hs i) zi)).mp zi),
      fun zs => (h _ (zf.transitive _ _ sj zs)).mpr ((V.mem_succ _ _).mp zs)⟩
  · intro eq z _
    rw [eq]
    exact V.mem_succ _ _

private theorem inductiveSet (zf : SharpActualInnerZF V I) (i : Nat) :
    emClassGD V I (fun s => V.inductiveSet (s i)) := by
  have d : emClassGD V I (fun s =>
      (∃ e, I e ∧ e = V.empty ∧ V.mem e (s i)) ∧
        ∀ x, V.mem x (s i) → ∃ y, V.mem y (s i) ∧ y = V.succ x) := by
    apply emClassGD.both
    · apply emClassGD.some
      exact (zero zf).2.both (emClassGD.atom V I 0 (i+1))
    · apply emClassGD.allMem zf.emClassTransitive
      apply emClassGD.someMem zf.emClassTransitive
      exact succEq zf 0 1
  apply d.congr
  intro s _
  exact ⟨fun ⟨⟨_,_,e,b⟩,step⟩ => ⟨e ▸ b,fun x hx =>
    let ⟨_,hy,eq⟩ := step x hx
    eq ▸ hy⟩,fun h => ⟨⟨_,zf.zero,rfl,h.1⟩,fun x hx => ⟨_,h.2 x hx,rfl⟩⟩⟩

/-- Comparing inductive sets inside the class suffices because the
class contains the ambient least inductive set. -/
theorem omegaName (zf : SharpActualInnerZF V I) : emClassName V I V.omega := by
  have d : emClassGD V I (fun s => V.inductiveSet (s 0) ∧
      ∀ x, I x → V.inductiveSet x → V.sub (s 0) x) := by
    apply emClassGD.both (inductiveSet zf 0)
    apply emClassGD.every
    apply emClassGD.imp (inductiveSet zf 0)
    apply emClassGD.allMem zf.emClassTransitive
    exact emClassGD.atom _ _ 0 1
  refine ⟨zf.actual_omega.1,d.congr ?_⟩
  intro s _
  exact ⟨fun h => V.laws.ext _ _ fun z =>
    ⟨h.2 _ zf.actual_omega.1 V.laws.infinity.1 z,V.laws.infinity.2 _ h.1 z⟩,
    fun eq => by rw [eq]; exact ⟨V.laws.infinity.1,fun x _ => V.laws.infinity.2 x⟩⟩

theorem children (zf : SharpActualInnerZF V I) : emClassName V I (sharpChildrenTags V) :=
  union zf (pair zf (pair zf (tag zf 5) (tag zf 6)) (pair zf (tag zf 7) (tag zf 7)))

theorem masks (zf : SharpActualInnerZF V I) : emClassName V I (sharpLiteralMasks V) :=
  let tail := pair zf (pair zf (tag zf 5) (tag zf 6)) (pair zf (tag zf 7) (tag zf 7))
  union zf (union zf (pair zf
    (pair zf (pair zf (zero zf) (pair zf (tag zf 0) (tag zf 1)))
      (pair zf (pair zf (tag zf 2) (tag zf 3)) (pair zf (tag zf 4) (tag zf 4))))
    (pair zf tail tail)))

end emClassName
end IU13B2.Dyadic.InternalTree.Loom
