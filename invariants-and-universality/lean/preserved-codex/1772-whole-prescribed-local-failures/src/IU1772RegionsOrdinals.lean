import IU1772RegionsSupport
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

def derive (C O Y F K : ZFSet.{u}) (x y p : ZFSet.{u}) :=
  pair x p ∈ K ∧ y ∈ Y ∧ Hit C O F (pair x y) p

def deriveTest {α : Type (u+1)} {ctx : Env M α} {d l m s v f' k' g' : α → ZFSet.{u}}
    (W : Space M) (c : Slot ctx d) (o : Slot ctx l) (y : Slot ctx m)
    (f : Slot ctx s) (k : Slot ctx v) (i : Slot ctx f') (j : Slot ctx k') (p : Slot ctx g') :
    Test ctx (fun a => derive (d a) (l a) (m a) (s a) (v a) (f' a) (k' a) (g' a)) :=
  (Test.edge W i p k).and ((Test.mem j y).and (Test.someIn W c
    ((Test.edge W p.up Slot.new o.up).and (tripleTest W i.up j.up Slot.new f.up))))

variable {P : InternalForcing M} {G : Set P.Conditions}

def Occurs (P : InternalForcing M) (G : Set P.Conditions) (Y F K x y : ZFSet.{u}) :=
  ∃ p ∈ G, derive P.carrier P.orderCode Y F K x y p.val

theorem recover_value (gen : Generic P G) (h : Occurs P G Y F K x y) :
    Flips.Seen P G F (pair x y) := by
  obtain ⟨p,hp,_,_,q,k,l,m⟩ := h
  exact ⟨⟨_,k⟩,gen.upward hp l,m⟩

theorem compress_values (W : Space M) (ac : Indexing M) (tm : t ∈ M) (nt : Next M n t)
    (cc : ChainCondition P t) (xm : X ∈ M) (ym : Y ∈ M) (fm : F ∈ M) (gen : Generic P G) :
    ∃ K ∈ M, (∀ x ∈ X, Below M (payload P.carrier K x) n) ∧
      ∀ x ∈ X, (∃ y ∈ Y, Flips.Seen P G F (pair x y)) → ∃ y ∈ Y, Occurs P G Y F K x y := by
  let R := pairSep (fun x p => ∃ y ∈ Y, pair (pair x y) p ∈ F) X P.carrier
  have v := two ym fm
  have rm : R ∈ M := relation W xm P.carrier_mem v _
    (Test.someIn W (parameter v 0).up.up
      (tripleTest W Slot.new.up.up Slot.new Slot.new.up (parameter v 1).up.up.up))
  obtain ⟨K,km,small,l,h⟩ := compress_cells W ac tm nt cc xm rm
  refine ⟨_,km,small,?_⟩
  rintro x hx ⟨y,hy,p,hp,b⟩
  obtain ⟨q,hq,c⟩ := (h _ gen _ hx).mpr ⟨p,hp,rel_pair.mpr ⟨hx,p.property,y,hy,b⟩⟩
  obtain ⟨r,a,s,k⟩ := l _ hx q c
  obtain ⟨_,_,z,hz,f⟩ := rel_pair.mp k
  exact ⟨_,hz,_,hq,c,hz,r,a,s,f⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Regions
end
