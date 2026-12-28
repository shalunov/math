import IU1772KeysStock
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Keys
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration Fusion.Badges Fusion.Address Fusion.Crossings
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}
variable {o o₁ o₂ l₁ l₂ m₁ m₂ : ZFSet.{u}}

def CutAt (N r k Δ T b c : ZFSet.{u}) :=
  ∃ a ∈ r, Band N r k a b ∧ ChoiceAt Δ T a b c

theorem cut_one (p : CutAt N r k Δ T b c) (q : CutAt N r k Δ T b j) : c = j := by
  obtain ⟨a,_,w,l⟩ := p
  obtain ⟨a',_,v,q⟩ := q
  have eq := band_unique w v
  subst a'
  exact cut_unique l q

structure Ledger (N r k Δ T X J : ZFSet.{u}) : Prop where
  jm : J ∈ N
  maps : ∀ b ∈ bands N r k, ∃ L, pair b L ∈ J
  unique : ∀ b f g, pair b f ∈ J → pair b g ∈ J → f = g
  index : ∀ b c L, CutAt N r k Δ T b c → pair b L ∈ J → Injects (keys N X b c) b L

variable {α : Type (u+1)} {ctx : Env N α}
variable {b' c' r' D' T' C' k' x' y' i' j' h' s' X' Y' L' K' B' J' R' E' m' n' l' o' G' F' a' A' H' I' f' u' p' q' z' w' v' : α → ZFSet.{u}}

def cutTest (W : Space N) (r : Slot ctx r') (k : Slot ctx k') (D : Slot ctx D')
    (T : Slot ctx T') (b : Slot ctx b') (c : Slot ctx c') :
    Test ctx (fun w => CutAt N (r' w) (k' w) (D' w) (T' w) (b' w) (c' w)) :=
  (Test.someIn W r (Test.and (bandTest W r.up k.up Slot.new b.up) (choiceTest W D.up T.up Slot.new b.up c.up)))

variable (d : Atlas N r O t k Δ T U I)
include d

theorem cuts (w : b ∈ bands N r k) : ∃ c ∈ r, CutAt N r k Δ T b c := by
  have o := d.sing.1.1.1
  obtain ⟨a,h⟩ := (bands_iff o).mp w
  obtain ⟨c,v⟩ := choice_exists Δ T a b
  exact ⟨_,(level_band d h v).2.cr,a,o.1 _ h.1 _ h.2.2.2.1,h,v⟩

theorem sides (p : CutAt N r k Δ T b c) :
    OpenBand N r O t k b ∧ OpenBand N r O t k c ∧ c ⊆ b := by
  obtain ⟨a,_,w,l⟩ := p
  obtain ⟨u,v⟩ := level_band d w l
  refine ⟨u,v,?_⟩
  rcases (d.covered _ _ _ w l).pick with e|e
  · subst c
    exact u.rc.1.1.1 _ w.2.2.2.1
  subst c
  exact fun _ h => h

variable (cv : Canvas N r k X H)
include cv

theorem key_size (p : CutAt N r k Δ T b c) : Fits N b (keys N X b c) := by
  have W := d.space
  obtain ⟨a,_,w,l⟩ := p
  have h := (level_band d w l).1
  have u := d.covered _ _ _ w l
  have m := Badges.stack_mem W cv.xm u.top.bm
  have x : Fits N b (Badges.stack X b) := ⟨m,count_stack d cv.toCounted u.top.bm
    (h.rc.1.1.1 _ h.tc) u.top.sq⟩
  exact x.prod W u.top.bm u.top.sq ⟨short_mem W u.mid.bm m,u.room _ m x.2⟩

theorem ledger (py : Pow N X Y) : ∃ J, Ledger N r k Δ T X J := by
  have W := d.space
  have v := (((two d.tau cv.xm).cons d.index).cons (km d.toCut)).cons d.rm
  obtain ⟨Z,q⟩ := W.power (W.prod (W.prod cv.xm py.1) d.rm)
  have m := relation W (bands_mem d.toCut) q.1 v
    (fun b L => ∃ c ∈ r, CutAt N r k Δ T b c ∧ ∃ s ∈ N, s = keys N X b c ∧ Injects s b L)
    (Test.someIn W (parameter v 0).up.up (Test.and (cutTest W (parameter v 0).up.up.up (parameter v 1).up.up.up (parameter v 2).up.up.up (parameter v 3).up.up.up Slot.new.up.up Slot.new) (Test.ex (Test.and (keysTest W (parameter v 4).up.up.up.up Slot.new.up.up.up Slot.new.up Slot.new) (Test.inj W Slot.new Slot.new.up.up.up Slot.new.up.up)))))
  have all (b) (h : b ∈ bands N r k) :
      ∃ L ∈ Z, ∃ c ∈ r, CutAt N r k Δ T b c ∧ ∃ s ∈ N, s = keys N X b c ∧ Injects s b L := by
    obtain ⟨c,cr,w⟩ := cuts d h
    obtain ⟨km,L,l,i⟩ := key_size d cv w
    have br := d.sing.1.1.1.1 _ (mem_sep.mp h).1
    exact ⟨_,(q.2 _).mpr ⟨l,fun _ g => sub_product (keys_sub py) br (i.1.1 g)⟩,
      c,cr,w,_,km,rfl,i⟩
  obtain ⟨J,j,f,e⟩ := internal_choice W d.ac (bands_mem d.toCut) q.1 m all
  refine ⟨_,j,fun _ h => (f.2 _ h).exists,fun _ _ _ => single_value f,?_⟩
  intro b c L p h
  obtain ⟨c',_,w,_,_,rfl,i⟩ := e _ _ h
  exact cut_one w p ▸ i

end MixedBV.Ground.Relative.Native.Signed.Fusion.Keys
end
