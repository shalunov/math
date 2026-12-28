import RelayProjectBoth
import IU13BSkipFour
import IU13BSkipTable

set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree
open IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Skipped

namespace IU13B1.NativeCandidate
variable {V : ZFCModel.{0}} {π A : V.obj}

/-- Reuse the checked donor's four-coordinate Borel matrix over the
original B1 registered inputs. The four actual Borel maps are chosen
globally and agree on every real input. -/
theorem two_of_fourMatrix {P : V.obj → V.obj → Prop} (h : fourMatrix V P) : Two V P := by
  obtain ⟨W,m,e⟩ := h
  refine ⟨W,?_,e⟩
  intro X Y Z T rX rY rZ rT
  obtain ⟨x,bx,ex⟩ := rX.map
  obtain ⟨y,by',ey⟩ := rY.map
  obtain ⟨z,bz,ez⟩ := rZ.map
  obtain ⟨t,bt,et⟩ := rT.map
  exact (m x y z t bx by' bz bt).agree fun r hr => by
    rw [ex _ hr,ey _ hr,ez _ hr,et _ hr]

/-- The actual final mounted sign, including both old-coordinate Borel
patches and its genuine decoded continuation, is B1 SigmaTwo. -/
theorem sigmaTwo_of_mounted (d : Grid V π) (h : mountedSigns V A) : SigmaTwo V A := by
  have t := two_of_fourMatrix (h.matrices True)
  exact dual_project d t (fun x y _ _ => ⟨fun p => ⟨fun _ => trivial,fun _ => p⟩,fun p => p.mpr trivial⟩)

/-- The same authentic mounted result also classifies the complement. -/
theorem sigmaTwo_of_mounted_complement {B : V.obj} (d : Grid V π) (h : mountedSigns V A)
    (comp : ∀ x y, real V x → real V y → (V.atPair B x y ↔ ¬V.atPair A x y)) :
    SigmaTwo V B := by
  have t := two_of_fourMatrix (h.matrices False)
  apply dual_project d t
  intro x y hx hy
  exact (comp x y hx hy).trans ⟨fun n => ⟨n,False.elim⟩,fun n h => n.mp h⟩

end IU13B1.NativeCandidate

