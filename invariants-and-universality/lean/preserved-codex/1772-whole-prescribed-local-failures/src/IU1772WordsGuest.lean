import IU1772WordsIndex
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Words
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def links (I n F x y : ZFSet.{u}) := x ∈ I ∧ y ∈ n ∧ ∃ p ∈ F, Writes x y p
def guest (I n F : ZFSet.{u}) := pairSep (fun x y => links I n F x y ∨ links I n F y x)
  (I ∪ n) (I ∪ n)

def linksTest {α : Type (u+1)} {ctx : Env N α} {d l m s v : α → ZFSet.{u}}
    (W : Space N) (i : Slot ctx d) (n : Slot ctx l) (f : Slot ctx m)
    (x : Slot ctx s) (y : Slot ctx v) :
    Test ctx (fun w => links (d w) (l w) (m w) (s w) (v w)) :=
  (Test.mem x i).and ((Test.mem y n).and (Test.someIn W f
    (writesTest W x.up y.up Slot.new)))

theorem guest_mem (W : Space N) (im : I ∈ N) (nm : n ∈ N) (fm : F ∈ N) :
    guest I n F ∈ N := by
  let v := (two im nm).cons fm
  exact relation W (W.union im nm) (W.union im nm) v _
    ((linksTest W (parameter v 1).up.up (parameter v 2).up.up (parameter v 0).up.up Slot.new.up Slot.new).or (linksTest W (parameter v 1).up.up (parameter v 2).up.up (parameter v 0).up.up Slot.new Slot.new.up))

theorem guest_simple (sep : ∀ i ∈ I, i ∉ n) : Simple (I ∪ n) (guest I n F) := by
  refine ⟨fun _ k => mem_prod.mp (rel_sub k),?_⟩
  intro x k
  constructor
  · intro l
    have p := (rel_pair.mp l).2.2.elim id id
    exact sep x p.1 p.2.1
  intro y l
  rw [guest,rel_pair,rel_pair]
  exact ⟨fun p => ⟨l,k,p.2.2.symm⟩,fun p => ⟨k,l,p.2.2.symm⟩⟩

variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
local notation "U₀" => upper d₀ lbl
variable {G : Set (Bank.site (Data.bank d₀) hi).Conditions} (gen : Generic (Bank.site (Data.bank d₀) hi) G)
local notation "G₀" => upperFilter P₀ U₀ G
local notation "N₀" => extension U₀ G₀
local notation "N₁" => extension P₀ G
variable (B : GroundZF M)
local notation "gu₀" => upper_generic d₀ hi lbl gen
local notation "Q₀" => Thin.quotient P₀ U₀ B gu₀
local notation "H₀" => Thin.residual P₀ U₀ B gu₀ G
local notation "ori" => Thin.original P₀ U₀ B gu₀
local notation "F₀" => filterSet U₀ G₀
local notation "F₁" => filterSet P₀ G
theorem guest_pair (ji : j ∈ I) (jn : j ∉ n) (zn : z ∈ n) :
    pair j z ∈ guest I n F₁ ↔ Word Q₀ H₀ j z := by
  constructor
  · intro l
    obtain ⟨_,_,p,h,w⟩ := (rel_pair.mp l).2.2.resolve_right (fun x => jn x.2.1)
    obtain ⟨q,rfl⟩ := mem_range.mp h
    exact ⟨⟨_,fiber_condition d₀ hi lbl gen B q.val q.property⟩,q.property,w⟩
  rintro ⟨q,k,w⟩
  exact rel_pair.mpr ⟨mem_union.mpr (.inl ji),mem_union.mpr (.inr zn),
    .inl ⟨ji,zn,_,(mem_filterSet _ _ (ori q)).mpr k,w⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Words
end
