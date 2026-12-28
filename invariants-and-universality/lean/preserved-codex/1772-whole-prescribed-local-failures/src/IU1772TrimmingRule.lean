import IU1772KeysProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Trimming
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration Fusion.Badges Fusion.Address Fusion.Crossings Fusion.Keys
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}
variable {o o₁ o₂ l₁ l₂ m₁ m₂ : ZFSet.{u}}

def CodeBelow (N J b y q i : ZFSet.{u}) :=
  ∃ L ∈ N, pair b L ∈ J ∧ ∃ j ∈ i, pair (pair y q) j ∈ L

def Rule (N J b c v s i a w y q j : ZFSet.{u}) :=
  (v ∉ b ∧ EmptySet i ∧ EmptySet s) ∨
  (v ∈ b ∧ CodeBelow N J b y q i ∧
   ((a = b ∧ w ∈ b) → i = j) ∧
   (v ∉ c → EmptySet s) ∧
   (v ∈ c → y ∈ s ∧ ((a = b ∧ w ∈ c) → s = q)))

def Allowed (N r k Δ T J b v s i a w y q j : ZFSet.{u}) :=
  ∃ c ∈ r, CutAt N r k Δ T b c ∧ Rule N J b c v s i a w y q j

def MatchAt (N r k Δ T J H b x s i a y q j : ZFSet.{u}) :=
  pair x y ∈ H ∧ ∃ v ∈ r, ∃ w ∈ r, Info N x b v ∧ Info N y a w ∧
    Allowed N r k Δ T J b v s i a w y q j ∧ Allowed N r k Δ T J a w q j b v x s i

def Bond (N r k Δ T J H u v : ZFSet.{u}) :=
  ∃ b ∈ N, ∃ x ∈ N, ∃ s ∈ N, ∃ i ∈ N, u = copy b x s i ∧
  ∃ a ∈ N, ∃ y ∈ N, ∃ q ∈ N, ∃ j ∈ N, v = copy a y q j ∧
    MatchAt N r k Δ T J H b x s i a y q j

def trimEdges (N r k Δ T J H P : ZFSet.{u}) := pairSep (Bond N r k Δ T J H) P P

variable {α : Type (u+1)} {ctx : Env N α}
variable {b' c' r' D' T' C' k' x' y' i' j' h' s' X' Y' L' K' B' J' R' E' m' n' l' o' G' F' a' A' H' I' f' u' p' q' z' w' v' e' d' : α → ZFSet.{u}}

def codeTest (W : Space N) (J : Slot ctx J') (b : Slot ctx b') (y : Slot ctx y') (q : Slot ctx q')
    (i : Slot ctx i') : Test ctx (fun v => CodeBelow N (J' v) (b' v) (y' v) (q' v) (i' v)) :=
  (Test.ex (Test.and (Test.edge W b.up Slot.new J.up) (Test.someIn W i.up (locTest W Slot.new.up y.up.up q.up.up Slot.new))))

def ruleTest (W : Space N) (J : Slot ctx J') (b : Slot ctx b') (c : Slot ctx c')
    (v : Slot ctx v') (s : Slot ctx s') (i : Slot ctx i') (a : Slot ctx a') (w : Slot ctx w')
    (y : Slot ctx y') (q : Slot ctx q') (j : Slot ctx j') :
    Test ctx (fun z => Rule N (J' z) (b' z) (c' z) (v' z) (s' z) (i' z) (a' z) (w' z)
      (y' z) (q' z) (j' z)) :=
  (Test.or (Test.and (Test.not (Test.mem v b)) (Test.and (Test.EmptySet W i) (Test.EmptySet W s))) (Test.and (Test.mem v b) (Test.and (codeTest W J b y q i) (Test.and (Test.imp (Test.and (Test.eq a b) (Test.mem w b)) (Test.eq i j)) (Test.and (Test.imp (Test.not (Test.mem v c)) (Test.EmptySet W s)) (Test.imp (Test.mem v c) (Test.and (Test.mem y s) (Test.imp (Test.and (Test.eq a b) (Test.mem w c)) (Test.eq s q)))))))))

def allowedTest (W : Space N) (r : Slot ctx r') (k : Slot ctx k') (D : Slot ctx D') (T : Slot ctx T')
    (J : Slot ctx J') (b : Slot ctx b') (v : Slot ctx v') (s : Slot ctx s') (i : Slot ctx i')
    (a : Slot ctx a') (w : Slot ctx w') (y : Slot ctx y') (q : Slot ctx q') (j : Slot ctx j') :
    Test ctx (fun z => Allowed N (r' z) (k' z) (D' z) (T' z) (J' z) (b' z) (v' z) (s' z)
      (i' z) (a' z) (w' z) (y' z) (q' z) (j' z)) :=
  (Test.someIn W r (Test.and (cutTest W r.up k.up D.up T.up b.up Slot.new) (ruleTest W J.up b.up Slot.new v.up s.up i.up a.up w.up y.up q.up j.up)))

def matchAtTest (W : Space N) (r : Slot ctx r') (k : Slot ctx k') (D : Slot ctx D') (T : Slot ctx T')
    (J : Slot ctx J') (H : Slot ctx H') (b : Slot ctx b') (x : Slot ctx x') (s : Slot ctx s')
    (i : Slot ctx i') (a : Slot ctx a') (y : Slot ctx y') (q : Slot ctx q') (j : Slot ctx j') :
    Test ctx (fun z => MatchAt N (r' z) (k' z) (D' z) (T' z) (J' z) (H' z) (b' z) (x' z)
      (s' z) (i' z) (a' z) (y' z) (q' z) (j' z)) :=
  (Test.and (Test.edge W x y H) (Test.someIn W r (Test.someIn W r.up (Test.and (infoTest W x.up.up b.up.up Slot.new.up) (Test.and (infoTest W y.up.up a.up.up Slot.new) (Test.and (allowedTest W r.up.up k.up.up D.up.up T.up.up J.up.up b.up.up Slot.new.up s.up.up i.up.up a.up.up Slot.new y.up.up q.up.up j.up.up) (allowedTest W r.up.up k.up.up D.up.up T.up.up J.up.up a.up.up Slot.new q.up.up j.up.up b.up.up Slot.new.up x.up.up s.up.up i.up.up)))))))

theorem trim_mem (d : Atlas N r O t k Δ T U I) (cv : Canvas N r k X H)
    (j : Ledger N r k Δ T X J) (pm : P ∈ N) : trimEdges N r k Δ T J H P ∈ N := by
  have W := d.space
  have v := ((((two j.jm cv.hm).cons d.tau).cons d.index).cons (km d.toCut)).cons d.rm
  exact relation W pm pm v _
    (Test.ex (Test.ex (Test.ex (Test.ex (Test.and (copyTest W Slot.new.up.up.up Slot.new.up.up Slot.new.up Slot.new Slot.new.up.up.up.up.up) (Test.ex (Test.ex (Test.ex (Test.ex (Test.and (copyTest W Slot.new.up.up.up Slot.new.up.up Slot.new.up Slot.new Slot.new.up.up.up.up.up.up.up.up) (matchAtTest W (parameter v 0).up.up.up.up.up.up.up.up.up.up (parameter v 1).up.up.up.up.up.up.up.up.up.up (parameter v 2).up.up.up.up.up.up.up.up.up.up (parameter v 3).up.up.up.up.up.up.up.up.up.up (parameter v 4).up.up.up.up.up.up.up.up.up.up (parameter v 5).up.up.up.up.up.up.up.up.up.up Slot.new.up.up.up.up.up.up.up Slot.new.up.up.up.up.up.up Slot.new.up.up.up.up.up Slot.new.up.up.up.up Slot.new.up.up.up Slot.new.up.up Slot.new.up Slot.new)))))))))))

end MixedBV.Ground.Relative.Native.Signed.Fusion.Trimming
end
