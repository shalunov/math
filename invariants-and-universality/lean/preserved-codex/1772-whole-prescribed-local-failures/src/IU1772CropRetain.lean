import IU1772CropGraph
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
theorem retain (m : p₁ ∈ C₁) (k : b₁ ∈ C₁) (l : r ∈ C₁)
    (lr : pair p₁ r ∈ O₁) (u : Under r Z) : pair b₁ r ∈ O₁ := by
  obtain ⟨q,qm,h,hm,rfl⟩ := mem_prod.mp (Prefix.bounded d l)
  obtain ⟨r,rm,c,g,hg,rfl⟩ := decompose W P hn ht hy qm
  obtain ⟨ℓ,s⟩ := (stage_order d m l).mp lr
  have b' := (pair_mem_prod.mp (Prefix.bounded d k)).1
  obtain ⟨pm,gg⟩ := pair_mem_prod.mp b'
  have p' := (pair_mem_prod.mp (Prefix.bounded d m)).1
  have pr := ((together_le W P Q₀ pm (pair_mem_prod.mp p').2 rm hg).mp ℓ).1
  have ig := restrict_graph W P hn ht hy p' qm ℓ
  obtain ⟨_,am,_,bm,_⟩ := (first_iff hy).mp gg
  obtain ⟨_,cm,_,gm,_⟩ := (first_iff hy).mp hg
  obtain ⟨faces,targets⟩ := field_pair.mp u
  have cz := field_pair.mp (field_pair.mp faces)
  have sub : c ⊆ a ∩ Z := fun _ v => mem_inter.mpr ⟨ig.1 v,cz _ v⟩
  refine (stage_order d k l).mpr ⟨(together_le W P Q₀ pm gg rm hg).mpr
    ⟨pr,rel_pair.mpr ⟨gg,hg,(cmp_iff am bm cm gm).mpr ⟨sub,?_⟩⟩⟩,?_⟩
  · exact fun x v y w => (links_at (sub v) (sub w)).trans (ig.2 _ v _ w)
  intro x v
  obtain ⟨j,b,rfl,y,z,rfl,w⟩ := targets _ v
  exact keep (short_iff.mp (pair_mem_prod.mp (Prefix.bounded d m)).2).1 (s v) w
end MixedBV.Ground.Relative.Native.Signed.Fusion.Crop
end
