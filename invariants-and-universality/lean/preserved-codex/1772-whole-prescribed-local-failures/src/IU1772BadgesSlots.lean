import IU1772BadgesShapes
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Badges
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}

variable {α : Type (u+1)} {ctx : Env N α}
variable {b' c' r' D' T' C' k' x' y' i' j' h' s' v' : α → ZFSet.{u}}

def encTest (W : Space N) (v : Slot ctx v') (i : Slot ctx i') (j : Slot ctx j') (h : Slot ctx h')
    (s : Slot ctx s') (x : Slot ctx x') :
    Test ctx (fun w => x' w = enc (v' w) (i' w) (j' w) (h' w) (s' w)) := by
  apply (Test.ex (Test.and (Test.pairIs W j.up h.up Slot.new) (Native.packTest W x.up v.up i.up Slot.new s.up))).iff_of
  intro w m
  exact ⟨fun ⟨_,_,e,k⟩ => by rw [enc,← e]; exact k,fun l =>
    ⟨_,W.pairing (j.2 _ m).2 (h.2 _ m).2,rfl,l⟩⟩

def nameTest (W : Space N) (b : Slot ctx b') (v : Slot ctx v') (i : Slot ctx i')
    (j : Slot ctx j') (h : Slot ctx h') (s : Slot ctx s') (x : Slot ctx x') :
    Test ctx (fun w => x' w = name (b' w) (v' w) (i' w) (j' w) (h' w) (s' w)) := by
  apply (Test.ex (Test.and (encTest W v.up i.up j.up h.up s.up Slot.new) (Test.pairIs W b.up Slot.new x.up))).iff_of
  intro w m
  exact ⟨fun ⟨_,_,e,k⟩ => by rw [name,← e]; exact k,fun l =>
    ⟨_,W.pairing (W.pairing (v.2 _ m).2 (i.2 _ m).2)
      (W.pairing (W.pairing (j.2 _ m).2 (h.2 _ m).2) (s.2 _ m).2),rfl,l⟩⟩

def binTest (W : Space N) (C : Slot ctx C') (b : Slot ctx b') (c : Slot ctx c')
    (x : Slot ctx x') :
    Test ctx (fun w => x' w ∈ bin (C' w) (b' w) (Short N (c' w) (prod (b' w) (b' w)))) := by
  apply (Test.someIn W C (Test.someIn W b.up (Test.someIn W b.up.up (Test.someIn W b.up.up.up (Test.ex (Test.and (encTest W Slot.new.up.up.up.up Slot.new.up.up.up Slot.new.up.up Slot.new.up Slot.new x.up.up.up.up.up) (Test.and (Test.every W Slot.new (Test.prod W b.up.up.up.up.up.up b.up.up.up.up.up.up Slot.new)) (belowTest W c.up.up.up.up.up Slot.new)))))))).iff_of
  intro w m
  constructor
  · rintro ⟨v,hv,i,hi,j,hj,h,hh,s,sm,e,g,p⟩
    have eq : x' w = enc v i j h s := e
    rw [eq]
    exact bin_iff.mpr ⟨⟨hv,hi⟩,⟨hj,hh⟩,short_iff.mpr ⟨fun _ l => g _ l,sm,p⟩⟩
  intro h
  obtain ⟨v,hv,i,hi,j,hj,h,hh,s,l,e⟩ := bin_view h
  obtain ⟨g,m,p⟩ := short_iff.mp l
  exact ⟨v,hv,i,hi,j,hj,h,hh,s,m,e,fun _ a => g a,p⟩

def ValidAt (N r k Δ T C b y : ZFSet.{u}) :=
  ∃ a ∈ r, ∃ c ∈ r, Band N r k a b ∧ ChoiceAt Δ T a b c ∧ y ∈ bin C b (Short N c (prod b b))

def validTest (W : Space N) (r : Slot ctx r') (k : Slot ctx k') (D : Slot ctx D') (T : Slot ctx T')
    (C : Slot ctx C') (b : Slot ctx b') (y : Slot ctx y') :
    Test ctx (fun w => ValidAt N (r' w) (k' w) (D' w) (T' w) (C' w) (b' w) (y' w)) :=
  (Test.someIn W r (Test.someIn W r.up (Test.and (bandTest W r.up.up k.up.up Slot.new.up b.up.up) (Test.and (choiceTest W D.up.up T.up.up Slot.new.up b.up.up Slot.new) (binTest W C.up.up b.up.up Slot.new y.up.up)))))

end MixedBV.Ground.Relative.Native.Signed.Fusion.Badges
end
