import IU1772ShadePrescription
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Shade
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def column (H Z : ZFSet.{u}) := ZFSet.sep (fun a => EndAt a Z) H
theorem column_mem (W : Space M) (hm : H ∈ M) (zm : Z ∈ M) :
    column H Z ∈ M :=
  sep_mem W hm (two zm hm) _ (endTest (fun _ h _ k => W.down h k)
    input (parameter (two zm hm) 0))

theorem column_at : pair j (pair x z) ∈ column H Z ↔ pair j (pair x z) ∈ H ∧ Z = z :=
  mem_sep.trans (and_congr_right (fun _ => (field_pair.trans field_pair)))

theorem faithful_next (gv : Graph v c) (ga : Graph a b) (fresh : Z ∉ a)
    (sub : A ⊆ a) (ig : Faithful Z v c a b)
    (eq : Z ∈ v → ∀ x ∈ v, x ∈ Z → (x ∈ A ↔ pair Z x ∈ c)) :
    Faithful (insert Z Z) v c (insert Z a) (plant Z b A) := by
  obtain ⟨m,r⟩ := plant_graph ga sub fresh
  have lift {x} (h : x ∈ v) (k : x ∈ Z) := r.1 (ig.1 _ h k)
  have s {x} (zv : Z ∈ v) (xv : x ∈ v) (xz : x ∈ Z) :
      pair Z x ∈ plant Z b A ↔ pair Z x ∈ c :=
    (plant_edge ga fresh (ig.1 _ xv xz)).1.trans (eq zv x xv xz)
  refine ⟨?_,?_⟩
  · intro x h k
    rcases mem_insert_iff.mp k with rfl|k
    · exact mem_insert _ _
    exact lift h k
  intro x xv xk y yv yk
  rcases mem_insert_iff.mp xk with e|h <;> rcases mem_insert_iff.mp yk with l|k
  · subst x y
    exact iff_of_true (m.2.1 _ (mem_insert _ _)) (gv.2.1 _ xv)
  · subst x
    exact s xv yv k
  · subst y
    exact ⟨fun w => gv.2.2 _ yv _ xv ((s yv xv h).mp
      (m.2.2 _ (lift xv h) _ (mem_insert _ _) w)),fun w =>
        m.2.2 _ (mem_insert _ _) _ (lift xv h) ((s yv xv h).mpr (gv.2.2 _ xv _ yv w))⟩
  exact (r.2 _ (ig.1 _ xv h) _ (ig.1 _ yv k)).trans (ig.2 _ xv h _ yv k)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Shade
end
