import IU1772StationCodeRated
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.StationCode
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Entry (N O C n t X j χ V D J s H R i z : ZFSet.{u}) :=
  ∃ U ∈ N, (∀ a ∈ N, a ∈ U ↔ SmallObject N χ a) ∧
  ∃ T ∈ N, Sub T H ∧ Relative.Reads H D R T ∧ (∃ y ∈ U, z = pair i y) ∧
    InBest N O C n t U (insert D X) T j χ V D J s z

def args (O C n t X j χ V D J s H R : ZFSet.{u}) :=
  push O (push C (push n (push t (push X (push j (push χ (push V (push D (push J (push s (push H (push R (num)))))))))))))

def formula (W : Space N) (hv : Params N (push i (args O C n t X j χ V D J s H R))) :
    Test (root N (push i (args O C n t X j χ V D J s H R))) (Entry N O C n t X j χ V D J s H R i) :=
  let lbl : labels (root N (push i (args O C n t X j χ V D J s H R))) := fun m => parameter hv (m+14)
  Test.ex ((Test.all ((Test.mem Slot.new Slot.new.up).iff
    (smallTest W (parameter hv 7).up.up Slot.new))).and
    (Test.ex ((Test.Sub W Slot.new (parameter hv 12).up.up).and
      ((Test.reads W (parameter hv 12).up.up (parameter hv 9).up.up (parameter hv 13).up.up Slot.new).and
        ((Test.someIn W Slot.new.up (Test.pairIs W (parameter hv 0).up.up.up Slot.new input.up.up.up)).and
          (Test.someIn W (parameter hv 11).up.up (Test.someIn W Slot.new.up.up
            ((ratedFilter W lbl.up.up.up.up (parameter hv 1).up.up.up.up (parameter hv 2).up.up.up.up (parameter hv 3).up.up.up.up (parameter hv 4).up.up.up.up Slot.new.up.up.up (parameter hv 5).up.up.up.up Slot.new.up.up (parameter hv 6).up.up.up.up (parameter hv 7).up.up.up.up (parameter hv 8).up.up.up.up (parameter hv 9).up.up.up.up (parameter hv 10).up.up.up.up Slot.new.up Slot.new).and
              ((Test.mem input.up.up.up.up Slot.new).and
                (Test.every W Slot.new.up (Test.every W Slot.new.up.up.up.up
                  (ratedFilter W lbl.up.up.up.up.up.up (parameter hv 1).up.up.up.up.up.up (parameter hv 2).up.up.up.up.up.up (parameter hv 3).up.up.up.up.up.up (parameter hv 4).up.up.up.up.up.up Slot.new.up.up.up.up.up (parameter hv 5).up.up.up.up.up.up Slot.new.up.up.up.up (parameter hv 6).up.up.up.up.up.up (parameter hv 7).up.up.up.up.up.up (parameter hv 8).up.up.up.up.up.up (parameter hv 9).up.up.up.up.up.up (parameter hv 10).up.up.up.up.up.up Slot.new.up Slot.new).not)))))))))))

def code (W : Space N) (om : O ∈ N) (o : Digits O) : Sentence :=
  let h : Params N (push O (args O O O O O O O O O O O O O)) :=
    (((((((((((((((show Params N num from fun i => W.down om (o.mem i)).cons om).cons om).cons om).cons om).cons om).cons om).cons om).cons om).cons om).cons om).cons om).cons om).cons om).cons om)
  (formula W h).code

theorem spec (W : Space M) (om : O ∈ M) (o : Digits O)
    (V₀ : Space N) (hv : Params N (push i (args O C n t X j χ V D J s H R))) (m : x ∈ N) :
    Holds N (push x (push i (args O C n t X j χ V D J s H R))) (code W om o) ↔ Entry N O C n t X j χ V D J s H R i x := by
  have eq : code W om o = (formula V₀ hv).code := rfl
  rw [eq]
  exact (formula V₀ hv).sound x m
end MixedBV.Ground.Relative.Native.Signed.Fusion.StationCode
end
