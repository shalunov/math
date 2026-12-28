import IU1772DecodingCommon
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Decoding
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def Query (U A C O K L t x c z a : ZFSet.{u}) :=
  ∃ r ∈ C, pair r c ∈ O ∧ ∃ p ∈ C, ∃ q ∈ C, ∃ y ∈ t,
    pair r p ∈ O ∧ pair r q ∈ O ∧
    Hit U A K (pair (pair x y) p) a ∧ Hit U A L (pair (pair z q) y) a

variable {α : Type (u+1)} {ctx : Env M α}
    {d l m s v f' k' g' a' : α → ZFSet.{u}}

def testBit (W : Space M) (u : Slot ctx d) (a : Slot ctx l) (k : Slot ctx m)
    (x : Slot ctx s) (y : Slot ctx v) (p : Slot ctx f') (r : Slot ctx k') :
    Test ctx (fun i => Hit (d i) (l i) (m i) (pair (pair (s i) (v i)) (f' i)) (k' i)) := by
  apply ((Test.pairIs W x.up y.up Slot.new).and
    (Test.someIn W u.up ((Test.edge W r.up.up Slot.new a.up.up).and
      (tripleTest W Slot.new.up p.up.up Slot.new k.up.up)))).ex.iff_of
  intro i h
  exact ⟨fun ⟨_,_,e,w⟩ => by dsimp only at e w; subst_vars;exact w,
    fun q => ⟨_,W.pairing (x.inside h) (y.inside h),rfl,q⟩⟩

variable (P : InternalForcing M)
def answer (C O K L t x c n : ZFSet.{u}) :=
  pairSep (Query P.carrier P.orderCode C O K L t x c) n P.carrier

theorem answer_mem (W : Space M) (cm : C ∈ M) (om : O ∈ M) (km : K ∈ M) (lm : L ∈ M)
    (tm : t ∈ M) (xm : x ∈ M) (m : c ∈ M) (nm : n ∈ M) :
    answer P C O K L t x c n ∈ M := by
  let v := (((((((two P.carrier_mem P.order_mem).cons cm).cons om).cons km).cons lm).cons tm).cons xm).cons m
  let co := (parameter v 5).up.up.up.up.up.up
  let u := (parameter v 7).up.up.up.up.up.up
  let a := (parameter v 8).up.up.up.up.up.up
  exact relation W nm P.carrier_mem v _
    (Test.someIn W (parameter v 6).up.up
      ((Test.edge W Slot.new (parameter v 0).up.up.up (parameter v 5).up.up.up).and
        (Test.someIn W (parameter v 6).up.up.up
          (Test.someIn W (parameter v 6).up.up.up.up
            (Test.someIn W (parameter v 2).up.up.up.up.up
              ((Test.edge W Slot.new.up.up.up Slot.new.up.up co).and
                ((Test.edge W Slot.new.up.up.up Slot.new.up co).and
                  ((testBit W u a (parameter v 4).up.up.up.up.up.up (parameter v 1).up.up.up.up.up.up
                    Slot.new Slot.new.up.up Slot.new.up.up.up.up).and
                    (testBit W u a (parameter v 3).up.up.up.up.up.up Slot.new.up.up.up.up.up
                      Slot.new.up Slot.new Slot.new.up.up.up.up)))))))))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Decoding
end
