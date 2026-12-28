import IU1772UniformityMinimum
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

def inputs (O C n t U X T j χ V D J s : ZFSet.{u}) := push O (push C (push n (push t (push U (push X (push T (push j (push χ (push V (push D (push J (push s (num)))))))))))))

def bestTest (W : Space N) (hv : Params N (inputs O C n t U X T j χ V D J s)) :
    Test (root N (inputs O C n t U X T j χ V D J s)) (InBest N O C n t U X T j χ V D J s) :=
  let r : labels (root N (inputs O C n t U X T j χ V D J s)) := fun m => parameter hv (m+13)
  Test.someIn W (parameter hv 12) (Test.someIn W (parameter hv 4).up
    ((ratedTest W r.up.up (parameter hv 0).up.up (parameter hv 1).up.up (parameter hv 2).up.up (parameter hv 3).up.up (parameter hv 4).up.up (parameter hv 5).up.up (parameter hv 6).up.up (parameter hv 7).up.up (parameter hv 8).up.up (parameter hv 9).up.up (parameter hv 10).up.up (parameter hv 11).up.up Slot.new.up Slot.new).and
      ((Test.mem input.up.up Slot.new).and
        (Test.every W Slot.new.up (Test.every W (parameter hv 4).up.up.up
          (ratedTest W r.up.up.up.up (parameter hv 0).up.up.up.up (parameter hv 1).up.up.up.up (parameter hv 2).up.up.up.up (parameter hv 3).up.up.up.up (parameter hv 4).up.up.up.up (parameter hv 5).up.up.up.up (parameter hv 6).up.up.up.up (parameter hv 7).up.up.up.up (parameter hv 8).up.up.up.up (parameter hv 9).up.up.up.up (parameter hv 10).up.up.up.up (parameter hv 11).up.up.up.up Slot.new.up Slot.new).not)))))

def bestCode (W : Space N) (om : O ∈ N) (o : Digits O) : Sentence :=
  let h : Params N (inputs O O O O O O O O O O O O O) :=
    ((((((((((((((show Params N num from fun i => W.down om (o.mem i))).cons om).cons om).cons om).cons om).cons om).cons om).cons om).cons om).cons om).cons om).cons om).cons om).cons om
  (bestTest W h).code

set_option maxRecDepth 5000 in
theorem selection_spec (W : Space M) (om : O ∈ M) (o : Digits O)
    (V₀ : Space N) (hv : Params N (inputs O C n t U X T j χ V D J s)) (m : x ∈ N) :
    Holds N (push x (inputs O C n t U X T j χ V D J s)) (bestCode W om o) ↔ InBest N O C n t U X T j χ V D J s x := by
  have code : bestCode W om o = (bestTest V₀ hv).code := rfl
  rw [code]
  exact (bestTest V₀ hv).sound x m

end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniformity
end
