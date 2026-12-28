import IU1772AddressRecord
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Address
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration Fusion.Badges
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}

def Locator (_N I b h g : ZFSet.{u}) :=
  pair (pair b h) g ∈ I

def SlotOf (N r G I b x j : ZFSet.{u}) :=
  ∃ z ∈ r, Next N b z ∧ ∃ l ∈ N, ∃ f ∈ N, Entry G z l f ∧
    ∃ g ∈ N, Locator N I z l g ∧ ∃ i ∈ z, pair x i ∈ f ∧ pair i j ∈ g

variable {α : Type (u+1)} {ctx : Env N α}
variable {b' c' r' D' T' C' k' x' y' i' j' h' s' G' F' a' A' H' I' f' u' p' q' z' w' v' : α → ZFSet.{u}}

def locTest (W : Space N) (I : Slot ctx I') (b : Slot ctx b') (h : Slot ctx h')
    (g : Slot ctx G') : Test ctx (fun w => Locator N (I' w) (b' w) (h' w) (G' w)) := by
  apply (Test.ex (Test.and (Test.pairIs W b.up h.up Slot.new) (Test.edge W Slot.new g.up I.up))).iff_of
  intro w m
  exact ⟨fun ⟨_,_,e,k⟩ => by rw [Locator,← e]; exact k,fun l =>
    ⟨_,W.pairing (b.2 _ m).2 (h.2 _ m).2,rfl,l⟩⟩

def slotOfTest (W : Space N) (r : Slot ctx r') (G : Slot ctx G') (I : Slot ctx I')
    (b : Slot ctx b') (x : Slot ctx x') (j : Slot ctx j') :
    Test ctx (fun v => SlotOf N (r' v) (G' v) (I' v) (b' v) (x' v) (j' v)) :=
  (Test.someIn W r (Test.and (Test.next W b.up Slot.new) (Test.ex (Test.ex (Test.and (entryTest W G.up.up.up Slot.new.up.up Slot.new.up Slot.new) (Test.ex (Test.and (locTest W I.up.up.up.up Slot.new.up.up.up Slot.new.up.up Slot.new) (Test.someIn W Slot.new.up.up.up (Test.and (Test.edge W x.up.up.up.up.up Slot.new Slot.new.up.up) (Test.edge W Slot.new j.up.up.up.up.up Slot.new.up))))))))))

variable (d : Atlas N r O t k Δ T U I)
include d
variable (pc : Filtration.Placed N r O k D A F U G)
include pc

theorem slot_exists (w : Band N r k a b) (g : pair x b ∈ F) :
    ∃ j ∈ b, SlotOf N r G I b x j := by
  have W := d.space
  have tr : Transitive N := fun _ h _ l => W.down h l
  have ib := next_inf w.2.1 w.2.2.2
  obtain ⟨z,zr,bz,_⟩ := d.successors _ w.1 ib
  have zz : Band N r k b z :=
    ⟨zr,ib,fun _ h => ib.1.1.1 _ (band_k w (next_inf d.inf d.jump)) _ h,bz⟩
  have zb := (bands_iff d.sing.1.1.1).mpr ⟨_,zz⟩
  obtain ⟨l,f,e⟩ := pc.has _ zb
  obtain ⟨lz,⟨_,_,_,p,_⟩,b',_,h,q⟩ := pc.reads _ _ _ e
  have eq := band_unique h zz
  subst b'
  have xt := (pc.exactAt _ _ g).1
  have xz := tier_mono W d.rm d.digits (bz.2.1.1.1 _ bz.1) xt
  obtain ⟨i,u,_⟩ := p.1.2 _ xz
  have iz := (pair_mem_prod.mp (p.1.1 u)).2
  have il := q x (pair_mem_prod.mp (pc.fn.1 g)).1 xt i iz u
  obtain ⟨v,k⟩ := d.charts.has _ zb l lz
  have s := d.charts.reads _ _ _ _ zz k
  obtain ⟨j,m,_⟩ := s.1.2 _ il
  obtain ⟨lm,fm⟩ := field_mem tr (field_mem tr (W.down pc.gm e)).2
  exact ⟨_,(pair_mem_prod.mp (s.1.1 m)).2,z,zr,bz,l,lm,f,fm,e,v,
    (field_mem tr (W.down d.charts.im k)).2,k,i,iz,u,m⟩

omit d in
theorem slot_read (w : Band N r k b z) (h : pair z (pair l f) ∈ G)
    (e : SlotOf N r G I b x j) :
    ∃ g ∈ N, Locator N I z l g ∧ ∃ i ∈ z, pair x i ∈ f ∧ pair i j ∈ g := by
  obtain ⟨z',_,v,l',_,f',_,k,u⟩ := e
  have eq := next_unique v w.2.2.2
  subst z'
  obtain ⟨rfl,rfl⟩ := pair_inj.mp (pc.unique _ _ _ k h)
  exact u

end MixedBV.Ground.Relative.Native.Signed.Fusion.Address
end
