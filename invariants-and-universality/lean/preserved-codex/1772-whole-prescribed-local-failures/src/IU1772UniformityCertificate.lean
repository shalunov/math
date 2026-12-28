import IU1772UniformityQuality
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Uniformity
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
section
variable {α : Type (u+1)} {ctx : Env N α} {a b c d e f g i j k l o p q r s x y : α → ZFSet.{u}}
variable (W : Space N)
include W

def admissibleTest (r : labels ctx) (hn : Slot ctx a) (ht : Slot ctx b) (hu : Slot ctx c)
    (hx : Slot ctx d) (hT : Slot ctx e) (hj : Slot ctx j)
    (hi : Slot ctx i) (hf : Slot ctx f) (hy : Slot ctx y) :
    Test ctx (fun v => Station N (a v) (b v) (c v) ∅ (d v) (e v) (j v) (i v)
      (part (i v) (c v) (f v)) (y v)) := by
  apply ((partTest W hi.up hu.up hf.up Slot.new).and
    (stationTest W hn.up ht.up hu.up (r 0).up hx.up hT.up hj.up hi.up Slot.new hy.up)).ex.iff_of
  intro v l
  exact ⟨fun ⟨z,_,eq,h⟩ => by dsimp only at eq h; subst z; exact h,
    fun k => ⟨_,inter_mem W (hf.inside l) (W.prod (hi.inside l) (hu.inside l)),rfl,k⟩⟩

def qualityTest (r : labels ctx) (ho : Slot ctx o) (hc : Slot ctx g) (hn : Slot ctx a)
    (ht : Slot ctx b) (hu : Slot ctx c) (hx : Slot ctx d) (hT : Slot ctx e)
    (hj : Slot ctx j) (hf : Slot ctx f) :
    Test ctx (fun v => Quality N (o v) (g v) (a v) (b v) (c v) (d v) (e v) (j v) (f v)) := by
  apply (((Test.func W ht hu hf).and (Test.every W ht (Test.every W hu.up
    ((Test.edge W Slot.new.up Slot.new hf.up.up).imp
      (admissibleTest W r.up.up hn.up.up ht.up.up hu.up.up hx.up.up hT.up.up hj.up.up
        Slot.new.up hf.up.up Slot.new))))).and
    (Test.every W ht (Test.every W hu.up
      ((Test.edge W Slot.new.up Slot.new hf.up.up).imp
        ((Test.mem hT.up.up Slot.new).and
          (internalTest W r.up.up ho.up.up hc.up.up hu.up.up Slot.new)))))).iff_of
  intro v _
  exact and_congr ⟨fun ⟨fn,q⟩ => ⟨fn,fun _ k _ p => q _ k _ (pair_mem_prod.mp (fn.1 p)).2 p⟩,
    fun ⟨fn,q⟩ => ⟨fn,fun _ k _ _ p => q _ k _ p⟩⟩ Iff.rfl
end

end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniformity
end
