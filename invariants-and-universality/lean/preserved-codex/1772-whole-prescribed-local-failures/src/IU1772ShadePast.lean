import IU1772ShadeLight
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Shade
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def color (M D V t Γ B₀ O I Z B E H f p z : ZFSet.{u}) :=
  (pair Z z ∈ B ∨ pair Z z ∈ E) ∨
    ∃ j ∈ I, ∃ x ∈ t, ∃ y ∈ t, pair j (image x Z) ∈ H ∧ pair j (image y z) ∈ f ∧
      light M D V t Γ B₀ O j x y p

theorem color_mem (W : Space M) (dm : D ∈ M) (vm : V ∈ M) (tm : t ∈ M)
    (gm : Γ ∈ M) (bm : B₀ ∈ M) (om : O ∈ M) (im : I ∈ M) (zm : Z ∈ M)
    (m : b ∈ M) (l : E ∈ M) (hm : H ∈ M) (fm : f ∈ M) (pm : p ∈ M) (am : a ∈ M) :
    ZFSet.sep (color M D V t Γ B₀ O I Z b E H f p) a ∈ M := by
  have r := ((((two fm pm).cons hm).cons l).cons m).cons zm
  have q := (((r.cons im).cons om).cons bm).cons gm
  have v := (((q.cons tm).cons (letters_mem W tm)).cons vm).cons dm
  exact sep_mem W am v _
    (((Test.edge W (parameter v 8) input (parameter v 9)).or
      (Test.edge W (parameter v 8) input (parameter v 10))).or
      (Test.someIn W (parameter v 7)
        (Test.someIn W (parameter v 3).up (Test.someIn W (parameter v 3).up.up
          ((markTest W Slot.new.up.up Slot.new.up (parameter v 8).up.up.up (parameter v 11).up.up.up).and
            ((markTest W Slot.new.up.up Slot.new input.up.up.up (parameter v 12).up.up.up).and
              (lightTest W (t := t) (parameter v 0).up.up.up (parameter v 1).up.up.up
                (parameter v 2).up.up.up (parameter v 4).up.up.up (parameter v 5).up.up.up
                (parameter v 6).up.up.up Slot.new.up.up Slot.new.up Slot.new (parameter v 13).up.up.up)))))))

def Faithful (Z v b a c : ZFSet.{u}) :=
  (∀ x ∈ v, x ∈ Z → x ∈ a) ∧
    ∀ x ∈ v, x ∈ Z → ∀ y ∈ v, y ∈ Z → (pair x y ∈ c ↔ pair x y ∈ b)

def Past (H S Z v b w c a E f : ZFSet.{u}) :=
  (∀ x ∈ S, x ∈ Z → x ∈ a) ∧ Old H Z f ∧ Faithful Z v b a E ∧ Faithful Z w c a E

theorem past_mono (r : Past H S Z v b w c a E f) (l : Induced X Y a E) (s : f ⊆ g) :
    Past H S Z v b w c X Y g := by
  have step {v b} (k : Faithful Z v b a E) : Faithful Z v b X Y :=
    ⟨fun _ h z => l.1 (k.1 _ h z),fun x h z y u r =>
      (l.2 x (k.1 _ h z) y (k.1 _ u r)).trans (k.2 _ h z _ u r)⟩
  exact ⟨fun _ h z => l.1 (r.1 _ h z),fun _ _ _ k z => s (r.2.1 _ _ _ k z),
    step r.2.2.1,step r.2.2.2⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Shade
end
