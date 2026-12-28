import IU1772CropOrdered
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Crop
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (W : Space M) (P : InternalForcing M)
    (hn : n ∈ M) (ht : t ∈ M) (hy : Pow M (prod t t) Y)
    (d : Iteration (together W P (firstOrder W hn ht hy)) n t e R B₀ V Γ) (im : i ∈ M)
local notation "Q₁" => Prefix.stage d im
local notation "C₁" => InternalForcing.carrier Q₁
local notation "O₁" => InternalForcing.orderCode Q₁
local notation "F₁" => Quotient.graph M C₁ (InternalForcing.carrier P)
variable (B : GroundZF M) {G : Set P.Conditions} (g₀ : Generic P G)
local notation "F₂" => graph_mem W (InternalForcing.carrier_mem Q₁) (InternalForcing.carrier_mem P)
local notation "S₁" => slice P Q₁ B F₂ g₀
local notation "Fg" => filterSet P G
local notation "Q₀" => firstOrder W hn ht hy
local notation "Np" => extension P G
local notation "A₀" => together W P Q₀
local notation "C₀" => InternalForcing.carrier A₀
local notation "O₀" => InternalForcing.orderCode A₀
local notation "H₀" => host M t C₀
local notation "H₁" => pull M (prod t t) C₁ H₀
local notation "p₀" => pair p (pair a b)
local notation "p₁" => pair p₀ f
local notation "b₀" => pair p (pair (a ∩ Z) (links a b Z))
local notation "b₁" => cropped e t p a b f Z
variable (s : i ⊆ e) (o : OrdinalSet i) (ji : j ∈ i) (jk : pair j K ∈ B₀)
local notation "jm" => Space.down W (Iteration.em d) (s ji)
local notation "Qⱼ" => Prefix.stage d jm
local notation "Cⱼ" => InternalForcing.carrier Qⱼ
local notation "Oⱼ" => InternalForcing.orderCode Qⱼ
local notation "Wⱼ" => wire M (prod t t) Cⱼ R j
local notation "Gⱼ" => guest M t Cⱼ K
local notation "Hⱼ" => pull M (prod t t) Cⱼ H₀
local notation "pⱼ" => pair p₀ (trim j t f)
local notation "bⱼ" => pair b₀ (trim j t (strip e t f Z))
include jk o in
theorem gate (N₁ : Code P) (eq : Wⱼ = pull M (prod t t) Cⱼ
      (lifted W P Q₀ n t (heights P B ht N₁)))
    (oz : OrdinalSet Z) (m : p₁ ∈ C₁) (h : Supported d im s p₁) (pa : touch f t ⊆ a)
    (m' : bⱼ ∈ Cⱼ) :
    Admitted d (s ji) K b₀ (strip e t f Z) := by
  have adm := ((stage_iff d im s).mp m).2.2.2 _ ji _ jk
  have k := restrict_stage d s jm (o.sub ji) (o.1 _ ji) m
  intro c l u
  obtain ⟨one,two⟩ := adm _ l (strip_sub u)
  constructor
  · rcases shapes.mp l with ⟨x,hx,z,hz,rfl⟩|⟨z,hz,rfl⟩
    · obtain ⟨v,yes⟩ := (image_iff W ht hx hz).mp one
      refine (image_iff W ht hx hz).mpr ⟨v,?_⟩
      rw [eq] at yes ⊢
      exact transfer_yes W P Q₀ d jm B ht N₁ (d.ord.1 _ (s ji)) (o.sub ji) hx hz k m' yes
    exact outside_ok ht (W.down ht hz)
  intro b' r v
  have old := two _ r (strip_sub v)
  rcases shapes.mp l with ⟨x,hx,z,hz,rfl⟩|⟨z,hz,rfl⟩ <;>
    rcases shapes.mp r with ⟨y,hy',w,hw,rfl⟩|⟨w,hw,rfl⟩
  · rcases comparable (oz.sub (strip_target v)) (oz.sub (strip_target u)) with wz|zw
    · exact (ordered_pair W P hn ht hy d im s o ji jk oz m h pa m' hx hz u hy' hw v wz).1
    exact (ordered_pair W P hn ht hy d im s o ji jk oz m h pa m' hy' hw v hx hz u zw).2
  · exact (mixed_iff W ht hx hz hw).1.mpr ((mixed_iff W ht hx hz hw).1.mp old)
  · exact (mixed_iff W ht hy' hw hz).2.mpr ((mixed_iff W ht hy' hw hz).2.mp old)
  exact outside_pair ht (W.down ht hz) (W.down ht hw)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Crop
end
