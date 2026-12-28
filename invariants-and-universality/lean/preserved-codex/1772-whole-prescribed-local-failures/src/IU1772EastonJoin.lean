import IU1772EastonMeet
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Easton
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (b₀ : Bank M D U A R) (hm : H ∈ M) (hs : H ⊆ D)
local notation "P₀" => Bank.forcing b₀
local notation "Q₀" => Bank.left b₀ hm hs
local notation "T₀" => Bank.right b₀ hm
local notation "h₀" => Bank.project b₀ hm hs
local notation "t₀" => Bank.project b₀ (diff_mem (Bank.space b₀) (Bank.dom b₀) hm)
  (fun _ a => And.left (mem_sdiff.mp a))

def unite (p : (Q₀).Conditions) (q : (T₀).Conditions) : (P₀).Conditions :=
  ((b₀.factor hm hs).symm (⟨p⟩,⟨q⟩)).cond

theorem below_join {s : (P₀).Conditions} {p : (Q₀).Conditions} {q : (T₀).Conditions} :
    (P₀).le s (unite b₀ hm hs p q) ↔ (Q₀).le (h₀ s) p ∧ (T₀).le (t₀ s) q := by
  change (⟨s⟩ : Node P₀) ≤ (b₀.factor hm hs).symm (⟨p⟩,⟨q⟩) ↔ _
  rw [← (b₀.factor hm hs).le_iff_le,OrderIso.apply_symm_apply]
  rfl

theorem unite_mono {p r : (Q₀).Conditions} {q s : (T₀).Conditions}
    (a : (Q₀).le p r) (b : (T₀).le q s) :
    (P₀).le (unite b₀ hm hs p q) (unite b₀ hm hs r s) :=
  (b₀.factor hm hs).symm.monotone (show ((⟨p⟩,⟨q⟩) : Node Q₀ × Node T₀) ≤ (⟨r⟩,⟨s⟩) from ⟨a,b⟩)

theorem reunite (s : (P₀).Conditions) : unite b₀ hm hs (h₀ s) (t₀ s) = s :=
  congrArg Node.cond ((b₀.factor hm hs).symm_apply_apply ⟨s⟩)

theorem unite_filter {G : Set (P₀).Conditions} (g : Generic P₀ G)
    {p : (Q₀).Conditions} {q : (T₀).Conditions} (l : p ∈ h₀ '' G) (r : q ∈ t₀ '' G) :
    unite b₀ hm hs p q ∈ G := by
  obtain ⟨x,hx,rfl⟩ := l
  obtain ⟨y,hy,rfl⟩ := r
  obtain ⟨s,u,a,b⟩ := g.directed hx hy
  exact g.upward u ((below_join b₀ hm hs).mpr ⟨b₀.project_mono hm hs a,
    b₀.project_mono (diff_mem b₀.space b₀.dom hm) (fun _ v => (mem_sdiff.mp v).1) b⟩)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Easton
end
