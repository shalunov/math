import IU1772FiltrationProduct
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

def degrees (N r O : ZFSet.{u}) := cards N r ∪ O

def enc (v i j h s : ZFSet.{u}) := pack v i (pair j h) s

def name (b v i j h s : ZFSet.{u}) := pair b (enc v i j h s)

def bin (C b Z : ZFSet.{u}) := prod (prod C b) (prod (prod b b) Z)

theorem bin_iff : enc v i j h s ∈ bin C b Z ↔
    (v ∈ C ∧ i ∈ b) ∧ (j ∈ b ∧ h ∈ b) ∧ s ∈ Z := by
  simp only [enc,pack,bin,pair_mem_prod]

theorem bin_view (p : x ∈ bin C b Z) :
    ∃ v ∈ C, ∃ i ∈ b, ∃ j ∈ b, ∃ h ∈ b, ∃ s ∈ Z, x = enc v i j h s := by
  obtain ⟨u,m,w,n,rfl⟩ := mem_prod.mp p
  obtain ⟨v,vc,i,k,rfl⟩ := mem_prod.mp m
  obtain ⟨q,l,s,ss,rfl⟩ := mem_prod.mp n
  obtain ⟨j,a,h,g,rfl⟩ := mem_prod.mp l
  exact ⟨_,vc,_,k,_,a,_,g,_,ss,rfl⟩

theorem bin_mem (W : Space N) (cm : C ∈ N) (bm : b ∈ N) (zm : Z ∈ N) :
    bin C b Z ∈ N := W.prod (W.prod cm bm) (W.prod (W.prod bm bm) zm)

theorem enc_eq :
    enc v i j h s = enc w a p q z ↔ v = w ∧ i = a ∧ j = p ∧ h = q ∧ s = z := by
  simp only [enc,pack,pair_inj,and_assoc]

theorem name_eq :
    name b v i j h s = name c w a p q z ↔ b = c ∧ v = w ∧ i = a ∧ j = p ∧ h = q ∧ s = z := by
  rw [name,name,pair_inj,enc_eq]

variable (d : Atlas N r O t k Δ T U I)
include d

theorem degrees_mem : degrees N r O ∈ N := by
  exact d.space.union (cards_mem d.space d.rm) d.om

theorem valid_degree (vr : v ∈ r) (a : Initial N v) : v ∈ degrees N r O := by
  by_cases h : FiniteOrdinal v
  · exact mem_union.mpr (.inr ((d.digits.2 _).mpr (finite_digit h)))
  exact mem_union.mpr (.inl (card_iff.mpr ⟨vr,a,h⟩))

theorem degrees_sub : degrees N r O ⊆ r := by
  intro v h
  exact (mem_union.mp h).elim (fun l => (card_iff.mp l).1) (fun l => digits_sub d.digits d.sing.1 l)

theorem level_band (w : Band N r k a b) (l : ChoiceAt Δ T a b c) :
    OpenBand N r O t k b ∧ OpenBand N r O t k c := by
  have p := d.covered _ _ _ w l
  have ta := w.2.2.1 _ d.jump.1
  have top : OpenBand N r O t k b := ⟨d.toCut,w.1,p.top.inf.1.1.1 _ p.ab.1 _ ta,p.top.reg⟩
  refine ⟨top,?_⟩
  rcases p.pick with e|e
  · subst c
    exact ⟨d.toCut,d.sing.1.1.1.1 _ w.1 _ p.ab.1,ta,p.mid.reg⟩
  exact e.symm ▸ top

theorem degrees_small (db : OpenBand N r O t k b) : SmallIn N b (degrees N r O) := by
  have W := d.space
  exact small_union W (cmem db) db.rc (cards_mem W d.rm) d.om
    ⟨_,db.tc,d.inf.1.1,d.labels⟩ ⟨_,oc db,d.digits.1,identity_below W d.om (fun _ h => h)⟩

theorem bin_size (w : Band N r k a b) (l : ChoiceAt Δ T a b c) :
    Fits N b (bin (degrees N r O) b (Short N c (prod b b))) := by
  have W := d.space
  have p := d.covered _ _ _ w l
  have bm := p.top.bm
  have sq := p.top.sq
  obtain ⟨j,jb,_,g⟩ := degrees_small d (level_band d w l).1
  have m := degrees_mem d
  have e : Fits N b (degrees N r O) := ⟨m,compose_injections W m (W.down bm jb) bm g
    (identity_below W (W.down bm jb) (p.top.inf.1.1.1 _ jb))⟩
  have b' : Fits N b b := ⟨bm,identity_below W bm fun _ h => h⟩
  exact (e.prod W bm sq b').prod W bm sq ((b'.prod W bm sq b').prod W bm sq
    ⟨short_mem W p.mid.bm (W.prod bm bm),p.room _ (W.prod bm bm) sq⟩)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Badges
end
