import IU1772WiresNeeded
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
def Supported {P : InternalForcing M} (d : Iteration P n t e R B₀ V Γ)
    {i : ZFSet.{u}} (im : i ∈ M) (s : i ⊆ e) (p : ZFSet.{u}) :=
  ∀ a f, p = pair a f → ∀ j (ji : j ∈ i), ∀ K, pair j K ∈ B₀ →
    let Q := Prefix.stage d (d.space.down d.em (s ji))
    ∀ x ∈ t, ∀ z ∈ t, pair j (image x z) ∈ f →
    ∀ y ∈ t, ∀ w ∈ t, pair j (image y w) ∈ f → w ⊆ z →
      ∃ b ∈ Q.carrier, Under b z ∧ Verdict Q.carrier Q.orderCode (guest M t Q.carrier K) x y b ∧
        pair p b ∈ (Prefix.stage d im).orderCode

def DenseAt (C A U : ZFSet.{u}) :=
  ∀ p ∈ C, ∃ q ∈ C, pair q p ∈ A ∧ q ∈ U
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
def roster {P : InternalForcing M} (d : Iteration P n t e R B₀ V Γ) {i : ZFSet.{u}} (im : i ∈ M) :=
  let A := Prefix.stage d im
  ready M A.carrier A.orderCode (tickets M (raw M P.carrier n t e) V t P.orderCode B₀ Γ
    A.orderCode (entries e t) A.carrier)

include g₀ in
theorem dense_roster (h : Hyp M D L) (sc : Scale M D L X) (dn : D ∈ n) (jd : j ∈ D)
    (s : i ⊆ e) (o : OrdinalSet i) (idx : Indexed M C₁) (hn : Indexed M n)
    (closed : ClosedAt Q₁ n) :
    roster d im ∈ M ∧ DenseAt (S₁).carrier (S₁).orderCode (roster d im) := by
  have m := ready_mem W Q₁ (ticket_code d im)
  refine ⟨m,?_⟩
  intro p pm
  obtain ⟨q,l,k⟩ := inherited_dense W P Q d im B g₀ s o m
    (saturate d im h sc dn jd s o idx hn closed) ⟨p,pm⟩
  exact ⟨_,q.property,l,k⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Wires
end
