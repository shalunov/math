import IU1772RectangleMarksLift
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.RectangleMarks
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Banner (C A R t p : ZFSet.{u}) :=
  ∃ q ∈ C, q ∈ R ∧ pair p q ∈ A ∧
    ∀ u, Mark p u → Mark q u ∨ Field u fun _ b => Field b fun x _ => x = t

def Clean (C t a f : ZFSet.{u}) :=
  touch f t ⊆ a ∧ Rectangle t a f ∧ Safeguard C t a f ∧ Separate C t a f

def Marked (C A R t p : ZFSet.{u}) :=
  Banner C A R t p ∧ ∃ u a b f, p = pair (pair u (pair a b)) f ∧ Clean C t a f

theorem banner_image (k : Banner C A R t (pair a f)) :
    ∃ q ∈ C, q ∈ R ∧ pair (pair a f) q ∈ A ∧
      ∀ j x z, x ∈ t → pair j (image x z) ∈ f → Mark q (pair j (image x z)) := by
  obtain ⟨q,qc,m,l,u⟩ := k
  refine ⟨q,qc,m,l,?_⟩
  intro j x z hx k
  rcases u _ (mark.mpr k) with h|h
  · exact h
  have e := field_pair.mp (field_pair.mp h)
  exact (ne_tag hx e).elim

theorem banner_old {P : InternalForcing M} (a : pair p f ∈ P.carrier)
    (k : pair p f ∈ R) :
    Banner P.carrier P.orderCode R t (pair p f) :=
  ⟨_,a,k,P.refl ⟨_,a⟩,fun _ h => .inl h⟩

theorem banner_extend {P : InternalForcing M} (a : pair p f ∈ P.carrier)
    (b : pair q g ∈ P.carrier) (l : pair (pair q g) (pair p f) ∈ P.orderCode)
    (k : Banner P.carrier P.orderCode R t (pair p f))
    (u : ∀ x ∈ g, x ∈ f ∨ Field x fun _ b => Field b fun x _ => x = t) :
    Banner P.carrier P.orderCode R t (pair q g) := by
  obtain ⟨w,v,r,m,e⟩ := k
  refine ⟨w,v,r,P.trans (p := ⟨_,b⟩) (q := ⟨_,a⟩) (r := ⟨_,v⟩) l m,?_⟩
  intro x h
  exact (u _ (mark.mp h)).elim (fun k => e _ (mark.mpr k)) Or.inr
end MixedBV.Ground.Relative.Native.Signed.Fusion.RectangleMarks
end
