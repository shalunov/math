import IU1772FiltrationSize
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Filtration
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


def Enters (N r O A B x b : ZFSet.{u}) :=
  x ∈ tier N r O A b ∧ ∀ j ∈ b, j ∈ B → x ∉ tier N r O A j

structure Flow (N r O k D A F : ZFSet.{u}) : Prop where
  dm : D ∈ N
  simp : Simple r D
  nums : NumbersAt N r D A
  fm : F ∈ N
  fn : IsFunc r (bands N r k) F
  exactAt : ∀ x b, pair x b ∈ F → Enters N r O A (bands N r k) x b

variable (d : Atlas N r O t k Δ T U I)
include d

theorem make_flow (dm : D ∈ N) (low : LowGraph N r r D) :
    ∃ A F, Flow N r O k D A F := by
  have W := d.space
  obtain ⟨A,n⟩ := numbers_at d.toLimitBase dm low.2
  have m := bands_mem d.toCut
  have v := ((two n.am m).cons d.om).cons d.rm
  have z := relation W d.rm m v (Enters N r O A (bands N r k))
    (Test.and (tierInTest W (parameter v 0).up.up (parameter v 1).up.up (parameter v 2).up.up Slot.new Slot.new.up) (Test.every W Slot.new (Test.imp (Test.mem Slot.new (parameter v 3).up.up.up) (Test.not (tierInTest W (parameter v 0).up.up.up (parameter v 1).up.up.up (parameter v 2).up.up.up Slot.new Slot.new.up.up)))))
  have all (x) (xr : x ∈ r) : ∃ b ∈ bands N r k, Enters N r O A (bands N r k) x b := by
    obtain ⟨b,bb,xb⟩ := above_band d.toCut xr
    have w : ∃ l ∈ r, l ∈ bands N r k ∧ x ∈ tier N r O A l :=
      ⟨b,(mem_sep.mp bb).1,bb,(tier_iff W d.rm d.digits).mpr ⟨xr,.inl xb⟩⟩
    obtain ⟨j,⟨_,⟨k,p⟩,h⟩,_⟩ := d.sing.1.1.1.least w
    exact ⟨j,k,p,fun _ l v q => h _ l ⟨v,q⟩⟩
  obtain ⟨F,fm,f,g⟩ := internal_choice W d.ac d.rm m z all
  exact ⟨A,F,dm,low.1.1,n,fm,f,g⟩

variable (fl : Flow N r O k D A F)
include fl

theorem in_tier (h : pair x a ∈ F) (s : a ⊆ b) : x ∈ tier N r O A b := by
  exact tier_mono d.space d.rm d.digits s (fl.exactAt _ _ h).1

theorem earlier (h : pair x j ∈ F) (g : pair y b ∈ F) (jb : j ∈ b)
    (adj : pair x y ∈ D) (l : pair x (pair a f) ∈ A) : b ⊆ a := by
  have o := d.sing.1.1.1
  have w := (pair_mem_prod.mp (fl.fn.1 g)).2
  obtain ⟨p,bp⟩ := (bands_iff o).mp w
  have pr := o.1 _ bp.1 _ bp.2.2.2.1
  obtain ⟨a',ar,g',q⟩ := fl.nums.entries _ (pair_mem_prod.mp (fl.fn.1 h)).1
  obtain ⟨rfl,rfl⟩ := pair_inj.mp (fl.nums.unique _ _ _ q l)
  rcases o.2.2 _ bp.1 _ ar with e|e|e
  · exact o.2.1 _ ar _ e
  · exact e ▸ (fun _ h => h : b ⊆ b)
  exfalso
  have ap : a' ⊆ p := by
    rcases o.2.2 _ ar _ pr with l|l|l
    · exact o.2.1 _ pr _ l
    · exact l ▸ (fun _ h => h : a' ⊆ a')
    exact (bp.2.2.2.2.2 _ e ⟨l,(fl.nums.value _ _ _ q).1⟩).elim
  obtain ⟨_,u⟩ := (bands_iff o).mp (pair_mem_prod.mp (fl.fn.1 h)).2
  have ij := next_inf u.2.1 u.2.2.2
  have jp := contained bp ij jb
  obtain ⟨i,v,_⟩ := (fl.nums.value _ _ _ q).2.2.1.2 _
    (payload_iff.mpr ⟨(pair_mem_prod.mp (fl.fn.1 g)).1,adj⟩)
  have ip := ap (pair_mem_prod.mp ((fl.nums.value _ _ _ q).2.2.1.1 v)).2
  have kp := jp (band_k u (next_inf d.inf d.jump))
  obtain ⟨s,sb,sp,is⟩ := within_band d.toCut pr bp.2.1 kp ip
  have step {z} (jb : j ⊆ z) (iz : i ∈ z) (bb : z ∈ bands N r k) (zp : z ⊆ p) : False := by
    have yr := (pair_mem_prod.mp (fl.fn.1 g)).1
    have zb : z ∈ b := by
      by_cases eq : z = p
      · exact eq.symm ▸ bp.2.2.2.1
      have zr := (mem_sep.mp bb).1
      exact bp.2.2.2.2.1.1.1 _ bp.2.2.2.1 _ (ord_cut (o.sub zr) bp.2.1.1.1 zp eq)
    have xy : pair x y ∈ steps N r z A := rel_pair.mpr
      ⟨(pair_mem_prod.mp (fl.fn.1 h)).1,yr,_,d.space.down d.rm ar,_,
        count_entry d.space fl.nums q,q,_,iz,v⟩
    exact (fl.exactAt _ _ g).2 _ zb bb ((tier_iff d.space d.rm d.digits).mpr
      ⟨yr,.inr ⟨_,in_tier d fl h jb,xy⟩⟩)
  rcases comparable ij.1.1 (o.sub (mem_sep.mp sb).1) with l|l
  · exact step l is sb sp
  exact step (fun _ h => h) (l is) (pair_mem_prod.mp (fl.fn.1 h)).2 jp

end MixedBV.Ground.Relative.Native.Signed.Fusion.Filtration
end
