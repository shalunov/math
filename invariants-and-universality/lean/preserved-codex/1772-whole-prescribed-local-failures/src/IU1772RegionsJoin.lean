import IU1772FlipsProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Regions
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem combine (W : Space N) (ac : Indexing N) (rm : r ∈ N)
    (sq : Below N (prod r r) r) (im : I ∈ N) (ir : Below N I r)
    (um : U ∈ N) (km : K ∈ N)
    (h : ∀ i ∈ I, Below N (payload U K i) r) :
    Below N (collect U I K) r := by
  obtain ⟨X,px⟩ := W.power (W.prod um rm)
  let code (i g : ZFSet.{u}) := ∃ a ∈ N, a = payload U K i ∧ Injects a r g
  let v := (two um km).cons rm
  have m : pairSep code I X ∈ N := relation W im px.1 v _
    (((payloadTest W (parameter v 1).up.up.up (parameter v 2).up.up.up Slot.new.up.up Slot.new).and
      (Test.inj W Slot.new (parameter v 0).up.up.up Slot.new.up)).ex)
  have ex (i) (hi : i ∈ I) : ∃ g ∈ X, code i g := by
    obtain ⟨g,gm,k⟩ := h i hi
    refine ⟨g,(px.2 g).mpr ⟨gm,?_⟩,_,payload_mem' W um km (W.down im hi),rfl,k⟩
    intro z hz
    obtain ⟨x,s,y,l,rfl⟩ := mem_prod.mp (k.1.1 hz)
    exact pair_mem_prod.mpr ⟨(payload_iff.mp s).1,l⟩
  obtain ⟨F,fm,fn,c⟩ := internal_choice W ac im px.1 m ex
  have good {i g} (l : pair i g ∈ F) : Injects (payload U K i) r g := by
    obtain ⟨_,_,rfl,q⟩ := c _ _ l
    exact q
  let R := pairSep (fun x p => Field p fun i j => ∃ g ∈ X, pair i g ∈ F ∧ pair x j ∈ g) U (prod I r)
  let d := two fm px.1
  have t := W.prod im rm
  have b : R ∈ N := relation W um t d _
    (fieldTest (fun _ l _ q => W.down l q) Slot.new
      (fun (a : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) i j => ∃ g ∈ X, pair i g ∈ F ∧ pair a.2.1 j ∈ g)
      (Test.someIn W (parameter d 1).up.up.up.up
        ((Test.edge W Slot.new.up.up Slot.new (parameter d 0).up.up.up.up.up).and
          (Test.edge W Slot.new.up.up.up.up Slot.new.up Slot.new))))
  have cm := collect_mem W um im km
  have z := (show Fits N r I from ⟨im,ir⟩).prod W rm sq
    (show Fits N r r from ⟨rm,identity_below W rm (fun _ l => l)⟩)
  refine compose_injections W cm t rm (thin_relation W cm (ac _ t) b ?_ ?_) z.2
  · intro x hx
    obtain ⟨xu,i,hi,w⟩ := collect_iff.mp hx
    obtain ⟨g,l,_⟩ := fn.2 i hi
    obtain ⟨j,k,_⟩ := (good l).1.2 _ (payload_iff.mpr ⟨xu,w⟩)
    have y := pair_mem_prod.mpr (And.intro hi (pair_mem_prod.mp ((good l).1.1 k)).2)
    exact ⟨_,y,rel_pair.mpr ⟨xu,y,field_pair.mpr ⟨_,(pair_mem_prod.mp (fn.1 l)).2,l,k⟩⟩⟩
  intro x y p q r
  obtain ⟨i,_,j,_,rfl⟩ := mem_prod.mp (rel_pair.mp q).2.1
  obtain ⟨g,_,l,k⟩ := field_pair.mp (rel_pair.mp q).2.2
  obtain ⟨a,_,u,f⟩ := field_pair.mp (rel_pair.mp r).2.2
  exact (good l).2 _ _ _ k (single_value fn u l ▸ f)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Regions
end
