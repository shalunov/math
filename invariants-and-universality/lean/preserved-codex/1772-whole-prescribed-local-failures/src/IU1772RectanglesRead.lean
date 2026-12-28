import IU1772RectanglesProductFilter
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Rectangles
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Events (U i j C F L x a : ZFSet.{u}) :=
  ∃ q ∈ C, pair x q ∈ F ∧ a = part i U q ∧ ∃ p ∈ L, pair i (pair j p) ∈ q

theorem events_mem (W : Space N) (um : U ∈ N) (im : i ∈ N) (jm : j ∈ N)
    (cm : C ∈ N) (fm : F ∈ N) (lm : L ∈ N) (xm : X ∈ N) (am : A ∈ N) :
    pairSep (Events U i j C F L) X A ∈ N := by
  have v := ((((two um im).cons jm).cons cm).cons fm).cons lm
  exact relation W xm am v _ (Test.someIn W (parameter v 2).up.up
    ((Test.edge W Slot.new.up.up Slot.new (parameter v 1).up.up.up).and
      ((partTest W (parameter v 5).up.up.up (parameter v 4).up.up.up Slot.new Slot.new.up).and
        (Test.someIn W (parameter v 0).up.up.up (markTest W (parameter v 5).up.up.up.up
          (parameter v 3).up.up.up.up Slot.new Slot.new.up)))))

variable (b₀ : Bank M D U A R) (hi : i ∈ D) (im : i ∈ M) (s : i ⊆ D)
    (sm : insert i i ∈ M) (inc : insert i i ⊆ D) (P : InternalForcing M)
    {G : Set b₀.forcing.Conditions}
local notation "Q₀" => Bank.left b₀ sm inc
local notation "H₀" => Bank.left b₀ im s
local notation "Gq" => Bank.project b₀ sm inc '' G
local notation "Gh" => Bank.project b₀ im s '' G
local notation "Gp" => MixedBank.projection b₀ hi P j G
variable (B : GroundZF M)
include B in
theorem read_over_site (g : Generic b₀.forcing G) (jm : j ∈ M)
    (l : MixedBank.Projects b₀ hi j P)
    (xm : X ∈ M) (yn : Y ∈ extension Q₀ Gq) :
    ∃ Z ∈ extension P Gp, ∀ x ∈ X, x ∈ Y ↔ ∃ a ∈ Gh, pair x a.val ∈ Z := by
  have gp := l.2 G g
  have W := generic_space B gp
  have sub := ground_subset_extension P (B.basic.checkFragment P) gp
  obtain ⟨F,fm,_,r⟩ := reading Q₀ B (b₀.project_generic sm inc g) xm yn
  have m := events_mem W (sub b₀.res) (sub im) (sub jm) (sub (Q₀).carrier_mem)
    (sub fm) (filterSet_mem_extension P (B.basic.checkFragment P) gp) (sub xm) (sub (H₀).carrier_mem)
  refine ⟨_,m,?_⟩
  intro x hx
  rw [r x hx]
  constructor
  · rintro ⟨q,t,e⟩
    obtain ⟨a,u,p,v,y,z⟩ := break_mem b₀ hi im s sm inc P l.1 q t
    exact ⟨a,u,rel_pair.mpr ⟨hx,a.property,q.val,q.property,e,y,_,(mem_filterSet P _ p).mpr v,z⟩⟩
  rintro ⟨a,u,k⟩
  obtain ⟨_,_,q,t,e,y,p,v,z⟩ := rel_pair.mp k
  rw [filterSet,mem_range] at v
  obtain ⟨w,rfl⟩ := v
  exact ⟨⟨q,t⟩,together_mem b₀ hi im s sm inc P g ⟨q,t⟩ a w.val u w.property y z,e⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Rectangles
end
