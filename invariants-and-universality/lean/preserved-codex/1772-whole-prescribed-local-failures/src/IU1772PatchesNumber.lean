import IU1772PatchesCut
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Patches
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


def Counts (N r D x w : ZFSet.{u}) :=
  Field w fun b g => Initial N b ∧ ∃ B ∈ N, Neighbors r D x B ∧ Below N b B ∧ Injects B b g

theorem count_mem (W : Space N) (rm : r ∈ N) (dm : D ∈ N) (ym : Y ∈ N) :
    pairSep (Counts N r D) r Y ∈ N := by
  have tr : Transitive N := fun _ h _ k => W.down h k
  have v := two rm dm
  refine relation W rm ym v _ ?_
  refine fieldTest tr Slot.new (fun (i : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) b g =>
    Initial N b ∧ ∃ B ∈ N, Neighbors r D i.2.1 B ∧ Below N b B ∧ Injects B b g) ?_
  exact (Test.and (Test.initial W Slot.new.up) (Test.ex (Test.and (Test.Neighbors W (parameter v 0).up.up.up.up.up (parameter v 1).up.up.up.up.up Slot.new.up.up.up.up Slot.new) (Test.and (Test.Below W Slot.new.up.up Slot.new) (Test.inj W Slot.new Slot.new.up.up Slot.new.up)))))

structure NumbersAt (N r D A : ZFSet.{u}) : Prop where
  am : A ∈ N
  entries : ∀ x ∈ r, ∃ b ∈ r, ∃ g, pair x (pair b g) ∈ A
  unique : ∀ x y z, pair x y ∈ A → pair x z ∈ A → y = z
  value : ∀ x b g, pair x (pair b g) ∈ A → Initial N b ∧
    Below N b (payload r D x) ∧ Injects (payload r D x) b g

theorem numbers_at (d : LimitBase N r O) (dm : D ∈ N) (c : Cap N r r D) :
    ∃ A, NumbersAt N r D A := by
  have W := d.space
  obtain ⟨Y,py⟩ := W.power (W.prod d.rm d.rm)
  have m := W.prod d.rm py.1
  have all (x) (h : x ∈ r) : ∃ w ∈ prod r Y, Counts N r D x w := by
    obtain ⟨B,bm,t,tr,n,l⟩ := c x h
    obtain ⟨b,br,i,e⟩ := cardinalize W d.rm d.sing.1 bm ⟨_,tr,l⟩
    have q := EqualSize.reverse W bm (W.down d.rm br) e
    obtain ⟨g,gm,j,_⟩ := e
    have gy : g ∈ Y := by
      refine (py.2 _).mpr ⟨gm,?_⟩
      intro z k
      obtain ⟨u,s,v,t,rfl⟩ := mem_prod.mp (j.1.1 k)
      exact pair_mem_prod.mpr ⟨n.1 _ s,d.sing.1.1.1.1 _ br _ t⟩
    exact ⟨_,pair_mem_prod.mpr ⟨br,gy⟩,field_pair.mpr ⟨i,_,bm,n,q,j⟩⟩
  obtain ⟨A,am,f,q⟩ := internal_choice W d.ac d.rm m (count_mem W d.rm dm m) all
  refine ⟨_,am,?_,fun _ _ _ => single_value f,?_⟩
  · intro x h
    obtain ⟨y,k,_⟩ := f.2 x h
    obtain ⟨b,br,g,_,rfl⟩ := mem_prod.mp (pair_mem_prod.mp (f.1 k)).2
    exact ⟨_,br,_,k⟩
  intro x b g k
  obtain ⟨i,_,_,n,s,t⟩ := field_pair.mp (q _ _ k)
  rw [← neighborhood_eq n]
  exact ⟨i,s,t⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Patches
end
