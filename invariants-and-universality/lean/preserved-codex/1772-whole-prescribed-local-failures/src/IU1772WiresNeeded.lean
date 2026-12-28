import IU1772WiresHit
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Wires
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (W : Space M) (P Q : InternalForcing M)
    (d : Iteration (together W P Q) n t e R B₀ V Γ) (im : i ∈ M)
local notation "Q₁" => Prefix.stage d im
local notation "C₁" => InternalForcing.carrier Q₁
local notation "O₁" => InternalForcing.orderCode Q₁
local notation "F₁" => Quotient.graph M C₁ (InternalForcing.carrier P)
variable (B : GroundZF M) {G : Set P.Conditions} (g₀ : Generic P G)
local notation "F₂" => graph_mem W (InternalForcing.carrier_mem Q₁) (InternalForcing.carrier_mem P)
local notation "S₁" => slice P Q₁ B F₂ g₀
local notation "Fg" => filterSet P G
local notation "A₀" => together W P Q
variable (ht : t ∈ M) (N₁ : Code P)
local notation "T₁" => heights P B ht N₁
local notation "R₁" => lifted W P Q n t T₁
local notation "U₁" => pull M (prod t t) C₁ R₁
local notation "J₀" => Space.down W (Iteration.em d)
variable (s : i ⊆ e) (o : OrdinalSet i) (ji : j ∈ i) (jk : pair j K ∈ B₀)
local notation "jm" => J₀ (s ji)
local notation "Q₂" => Prefix.stage d jm
local notation "Cⱼ" => InternalForcing.carrier Q₂
local notation "Oⱼ" => InternalForcing.orderCode Q₂
local notation "Wⱼ" => wire M (prod t t) Cⱼ R j
local notation "Gⱼ" => guest M t Cⱼ K
local notation "Hⱼ" => pull M (prod t t) Cⱼ R₁
local notation "T₃" => tickets M (raw M (InternalForcing.carrier A₀) n t e) V t
  (InternalForcing.orderCode A₀) B₀ Γ O₁ (entries e t) C₁
include o jk g₀ in
theorem needed (ot : OrdinalSet t) (eq : Wⱼ = Hⱼ)
    (ct : ∀ v ∈ t, ∀ z ∈ t, TraceAt (extension P G) t (N₁.get G) v z →
      ∀ x ∈ z, ∀ y ∈ z, ∃ c ∈ z, CoversAt Cⱼ Oⱼ Gⱼ Fg x y c)
    (a₀ : pair a f ∈ C₁) (l : Live Fg (pair a f))
    (hx : x ∈ t) (hz : z ∈ t) (k : pair j (image x z) ∈ f)
    (hy : y ∈ t) (hw : w ∈ t) (v : pair j (image y w) ∈ f) (wz : w ⊆ z)
    (dec : Settled C₁ O₁ T₃ f (pair a f)) :
    ∃ b ∈ Cⱼ, Under b z ∧ Verdict Cⱼ Oⱼ Gⱼ x y b ∧ pair (pair a f) b ∈ O₁ := by
  apply (ticket_hit d im (s ji) jk hx hz hy hw a₀).mp
  apply (dec _ k _ v).resolve_right
  obtain ⟨q,m,_,l,h⟩ := paired W P Q d im B g₀ ht N₁ s o ji jk ot eq ct a₀ l hx hz k hy hw v wz
  exact fun neg => neg q m l ((ticket_hit d im (s ji) jk hx hz hy hw m).mpr h)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Wires
end
