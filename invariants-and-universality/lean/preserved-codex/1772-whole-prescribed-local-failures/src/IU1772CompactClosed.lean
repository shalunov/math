import IU1772CompactBounded
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Compact
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (W : Space N) (Q : InternalForcing N) (zm : Z ∈ N)
local notation "C₁" => InternalForcing.carrier Q
local notation "O₁" => InternalForcing.orderCode Q
local notation "L₀" => lowOrder W Q zm

def Shaped (C : ZFSet.{u}) :=
  ∀ x ∈ C, ∃ p a b f, x = pair (pair p (pair a b)) f

theorem low_closed (shape : Shaped C₁) (cl : ExactClosed Q n) :
    ClosedAt L₀ n := by
  intro I hi v ev cmp
  let u (i) := Compact.old W Q zm (v i)
  have cmp' (i j) : Q.le (u i) (u j) ∨ Q.le (u j) (u i) :=
    (cmp i j).imp (low_le W Q zm _ _).mp (low_le W Q zm _ _).mp
  obtain ⟨q,l,a,b⟩ := cl _ hi u ev cmp'
  have low (i) : Under (u i).val Z := ((low_mem W Q zm _).mp (v i).property).2
  have z : Under q.val Z := by
    obtain ⟨p,w,g,f,r⟩ := shape _ q.property
    rw [r] at a b ⊢
    refine field_pair.mpr ⟨field_pair.mpr (field_pair.mpr ?_),?_⟩
    · intro x k
      obtain ⟨i,z⟩ := (a _).mp (vertex.mpr k)
      have y := low i
      obtain ⟨p,a,b,f,e⟩ := shape _ (u i).property
      rw [e] at y z
      exact (field_pair.mp (field_pair.mp (field_pair.mp y).1)) _ (vertex.mp z)
    intro x k
    obtain ⟨i,z⟩ := (b _).mp (mark.mpr k)
    have y := low i
    obtain ⟨p,a,b,f,e⟩ := shape _ (u i).property
    rw [e] at y z
    exact (field_pair.mp y).2 _ (mark.mp z)
  let y : (L₀).Conditions := ⟨_,(low_mem W Q zm _).mpr ⟨q.property,z⟩⟩
  exact ⟨y,fun i => (low_le W Q zm y (v i)).mpr (l i)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Compact
end
