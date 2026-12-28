import IU1772CanopyBands
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Canopy
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


theorem cut_unique (h : ChoiceAt D T a b c) (g : ChoiceAt D T a b j) : c = j := by
  rcases h with ⟨l,rfl⟩|⟨l,rfl⟩ <;> rcases g with ⟨p,rfl⟩|⟨p,rfl⟩
  · rfl
  · exact (p l).elim
  · exact (l p).elim
  rfl

theorem band_unique (h : Band N r k a b) (g : Band N r k j b) : a = j :=
  prior h.2.1.1 g.2.1.1 h.2.2.2 g.2.2.2

theorem contained (h : Band N r k a b) (l : Infinite N j) (jb : j ∈ b) : j ⊆ a := by
  rcases h.2.2.2.2.1.1.2.2 _ jb _ h.2.2.2.1 with k|k|k
  · exact h.2.1.1.1.1 _ k
  · subst j
    exact fun _ h => h
  exact (h.2.2.2.2.2 _ jb ⟨k,l.1⟩).elim

theorem band_k (h : Band N r k a b) (ik : Infinite N k) : k ∈ b := by
  by_cases e : k = a
  · exact e.symm ▸ h.2.2.2.1
  exact h.2.2.2.2.1.1.1 _ h.2.2.2.1 _ (ord_cut ik.1.1 h.2.1.1.1 (fun _ t => h.2.2.1 _ t) e)

theorem choice_exists (D T a b : ZFSet.{u}) : ∃ c, ChoiceAt D T a b c := by
  by_cases h : RangeAt D T b
  · exact ⟨a,.inl ⟨h,rfl⟩⟩
  exact ⟨b,.inr ⟨h,rfl⟩⟩

theorem sub_product (hx : X ⊆ a) (hy : Y ⊆ b) : prod X Y ⊆ prod a b := by
  intro z h
  obtain ⟨i,u,j,v,rfl⟩ := mem_prod.mp h
  exact pair_mem_prod.mpr ⟨hx u,hy v⟩

variable {α : Type (u+1)} {ctx : Env N α} {b' H' : α → ZFSet.{u}}

def uniTest (W : Space N) (b : Slot ctx b') (H : Slot ctx H') :
    Test ctx (fun v => Universal N (b' v) (H' v)) :=
  (Test.and (Test.Simple W b H) (Test.all (Test.imp (Test.Simple W b.up Slot.new) (Test.ex (Test.Induced W b.up.up Slot.new.up b.up.up H.up.up Slot.new)))))

structure Hosts (N r k U : ZFSet.{u}) : Prop where
  um : U ∈ N
  has : ∀ b ∈ bands N r k, ∃ H, pair b H ∈ U
  unique : ∀ b H G, pair b H ∈ U → pair b G ∈ U → H = G
  reads : ∀ b H, pair b H ∈ U → Universal N b H

theorem hosts (d : PaletteBound.Cut N r O t k)
    (u : ∀ b ∈ bands N r k, ∃ H ∈ N, Universal N b H) : ∃ U, Hosts N r k U := by
  have W := d.space
  obtain ⟨Y,p⟩ := W.power (W.prod d.rm d.rm)
  have m := bands_mem d
  have v := two d.rm p.1
  have e := relation W m p.1 v (Universal N) (uniTest W Slot.new.up Slot.new)
  have all (b) (h : b ∈ bands N r k) : ∃ H ∈ Y, Universal N b H := by
    obtain ⟨H,g,l⟩ := u _ h
    have s := d.sing.1.1.1.1 _ (mem_sep.mp h).1
    exact ⟨H,(p.2 _).mpr ⟨g,fun _ j => sub_product s s (mem_prod.mpr (l.1.1 _ j))⟩,l⟩
  obtain ⟨U,um,f,l⟩ := internal_choice W d.ac m p.1 e all
  exact ⟨_,um,fun _ h => (f.2 _ h).exists,fun _ _ _ => single_value f,l⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Canopy
end
