import IU1772SproutsPaint
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Sprouts
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


def Ink (N r t P A x m : ZFSet.{u}) :=
  ∃ y ∈ r, pair x y ∈ P ∧ ∃ b ∈ r, ∃ g ∈ N, Entry A y b g ∧
    (((x = y ∨ t ∉ b) ∧ m = ∅) ∨ (x ≠ y ∧ t ∈ b ∧ pair x m ∈ g))

theorem ink (d : Stock N r O t k Y Z) (p : Parents N r O D F P) (a : NumbersAt N r D A) :
    ∃ K ∈ N, IsFunc r r K ∧ ∀ x m, pair x m ∈ K → Ink N r t P A x m := by
  have W := d.space
  have v := (((two a.am (empty_mem W d.rm)).cons p.pm).cons (tmem d)).cons d.rm
  have m : pairSep (Ink N r t P A) r r ∈ N := relation W d.rm d.rm v _
    (Test.someIn W (parameter v 0).up.up (Test.and (Test.edge W Slot.new.up.up Slot.new (parameter v 2).up.up.up) (Test.someIn W (parameter v 0).up.up.up (Test.ex (Test.and (entryTest W (parameter v 3).up.up.up.up.up Slot.new.up.up Slot.new.up Slot.new) (Test.or (Test.and (Test.or (Test.eq Slot.new.up.up.up.up Slot.new.up.up) (Test.not (Test.mem (parameter v 1).up.up.up.up.up Slot.new.up))) (Test.eq Slot.new.up.up.up (parameter v 4).up.up.up.up.up)) (Test.and (Test.not (Test.eq Slot.new.up.up.up.up Slot.new.up.up)) (Test.and (Test.mem (parameter v 1).up.up.up.up.up Slot.new.up) (Test.edge W Slot.new.up.up.up.up Slot.new.up.up.up Slot.new)))))))))
  refine internal_choice W d.ac d.rm d.rm m ?_
  intro x xr
  obtain ⟨y,u,_⟩ := p.pf.2 _ xr
  have yr := (pair_mem_prod.mp (p.pf.1 u)).2
  obtain ⟨b,br,g,e⟩ := a.entries _ yr
  have gm := count_entry W a e
  by_cases l : x = y ∨ t ∉ b
  · exact ⟨_,r0 d.toCut,y,yr,u,b,br,g,gm,e,.inl ⟨l,rfl⟩⟩
  have ne := fun eq => l (.inl eq)
  have tb : t ∈ b := Classical.byContradiction fun h => l (.inr h)
  have adj := ((p.simple.2 _ xr).2 _ yr).mp
    (((p.back _ _ u).resolve_left fun h => ne h.2).1)
  have c := (a.value _ _ _ e).2.2
  obtain ⟨m,gx,_⟩ := c.1.2 x (payload_iff.mpr ⟨xr,adj⟩)
  exact ⟨_,d.sing.1.1.1.1 _ br _ (pair_mem_prod.mp (c.1.1 gx)).2,
    y,yr,u,b,br,g,gm,e,.inr ⟨ne,tb,gx⟩⟩

structure Marking (N r O t D F P U A H K : ZFSet.{u}) : Prop extends
    Parents N r O D F P, Paint N r O t D P U A H where
  nums : NumbersAt N r D A
  chart : ChartsAt N r O t D P U
  km : K ∈ N
  kf : IsFunc r r K
  tag : ∀ x m, pair x m ∈ K → Ink N r t P A x m

theorem ink_read (p : Marking N r O t D F P U A H K) (pr : pair y x ∈ P)
    (e : pair x (pair b g) ∈ A) (ne : x ≠ y) (mk : pair y m ∈ K) :
    (t ∉ b ∧ m = ∅) ∨ (t ∈ b ∧ pair y m ∈ g) := by
  obtain ⟨z,_,f,c,_,j,_,h,l⟩ := p.tag _ _ mk
  have eq := single_value p.pf f pr
  subst z
  obtain ⟨rfl,rfl⟩ := pair_inj.mp (p.nums.unique _ _ _ h e)
  exact l.imp (fun ⟨a,b⟩ => ⟨a.resolve_left ne.symm,b⟩) And.right

end MixedBV.Ground.Relative.Native.Signed.Fusion.Sprouts
end
