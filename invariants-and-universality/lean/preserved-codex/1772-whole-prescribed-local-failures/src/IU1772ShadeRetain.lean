import IU1772ShadePast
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
variable (se : i ⊆ e) (oi : OrdinalSet i)
local notation "Cs" => InternalForcing.carrier S₁
local notation "Os" => InternalForcing.orderCode S₁
local notation "Rs" => roster d im


variable (ji : j ∈ i) (jk : pair j K ∈ B₀)
local notation "jm" => Space.down W (Iteration.em d) (se ji)
local notation "Qⱼ" => Prefix.stage d jm
local notation "Cⱼ" => InternalForcing.carrier Qⱼ
local notation "Oⱼ" => InternalForcing.orderCode Qⱼ
local notation "Gⱼ" => guest M t Cⱼ K
local notation "D₁" => raw M C₀ n t e
local notation "Hⱼ" => pull M (prod t t) Cⱼ H₀
local notation "pj" => pair p₀ (trim j t f)
local notation "q₀" => pair q (pair v c)
local notation "q₁" => pair q₀ g
theorem past_retains (m : p₁ ∈ C₁) (k : q₁ ∈ C₁) (l : r ∈ C₁)
    (pq : pair p q ∈ P.orderCode) (qr : pair q₁ r ∈ O₁) (u : Under r Z)
    (ig : Faithful Z v c a b) (s : Old g Z f) :
    pair p₁ r ∈ O₁ := by
  obtain ⟨d',dm,h,_,rfl⟩ := mem_prod.mp (Prefix.bounded d l)
  obtain ⟨r,rm,v',c',hg,rfl⟩ := decompose W P hn ht hy dm
  obtain ⟨ℓ,sub⟩ := (stage_order d k l).mp qr
  have cp := (pair_mem_prod.mp (Prefix.bounded d m)).1
  have cq := (pair_mem_prod.mp (Prefix.bounded d k)).1
  obtain ⟨pm,gg⟩ := pair_mem_prod.mp cp
  obtain ⟨qm,qg⟩ := pair_mem_prod.mp cq
  have pr := ((together_le W P Q₀ qm qg rm hg).mp ℓ).1
  have ind := restrict_graph W P hn ht hy cq dm ℓ
  obtain ⟨_,am,_,bm,_⟩ := (first_iff hy).mp gg
  obtain ⟨_,cm,_,gm,_⟩ := (first_iff hy).mp hg
  obtain ⟨faces,targets⟩ := field_pair.mp u
  have cz := field_pair.mp (field_pair.mp faces)
  have su : v' ⊆ a := fun _ h => ig.1 _ (ind.1 h) (cz _ h)
  have rp := P.trans (p := ⟨_,pm⟩) (q := ⟨_,qm⟩) (r := ⟨_,rm⟩) pq pr
  refine (stage_order d m l).mpr ⟨(together_le W P Q₀ pm gg rm hg).mpr
    ⟨rp,rel_pair.mpr ⟨gg,hg,(cmp_iff am bm cm gm).mpr ⟨su,?_⟩⟩⟩,?_⟩
  · exact fun x v y w => (ig.2 _ (ind.1 v) (cz _ v) _ (ind.1 w) (cz _ w)).trans (ind.2 _ v _ w)
  intro x v
  obtain ⟨j,b,rfl,y,z,rfl,w⟩ := targets _ v
  exact s _ _ _ (sub v) w

include ji jk oi in
theorem side_light (m : p₁ ∈ C₁) (k : q₁ ∈ C₁) (sp : Supported d im se q₁)
    (pq : pair p q ∈ P.orderCode) (ig : Faithful Z v c a b) (s : Old g Z f)
    (xt : x ∈ t) (yt : y ∈ t) (zt : Z ∈ t) (wt : w ∈ t) (wz : w ⊆ Z)
    (zv : Z ∈ v) (wv : w ∈ v)
    (u : pair j (image x Z) ∈ g) (h : pair j (image y w) ∈ g) :
    pair Z w ∈ c ↔ light M D₁ V t Γ B₀ O₁ j x y p₁ := by
  obtain ⟨r,l,low,sign,below⟩ := sp _ _ rfl _ ji _ jk _ xt _ zt u _ yt _ wt h wz
  have r' : r ∈ C₁ := (rel_pair.mp below).2.1
  have le := past_retains W P hn ht hy d im m k r' pq below low ig s
  have sub := oi.1 _ ji
  have m' := restrict_stage d se jm (oi.sub ji) sub m
  have k' := restrict_stage d se jm (oi.sub ji) sub k
  have lk := horizontal d im se jm sub k k' l below
  have lm := horizontal d im se jm sub m m' l le
  obtain ⟨d₁,_,v⟩ := transfer_verdict (P := Qⱼ) (a := ⟨_,k'⟩) (b := ⟨_,m'⟩) (r := ⟨_,l⟩)
    lk lm sign
  have adm := ((stage_iff d im se).mp k).2.2.2 _ ji _ jk
  have ag := ((two_images W ht xt yt zt wt).mp ((adm _ (shapes.mpr (.inl ⟨_,xt,_,zt,rfl⟩))
    u).2 _ (shapes.mpr (.inl ⟨_,yt,_,wt,rfl⟩)) h)).2
  exact (sign_of_agree W P hn ht hy d jm k' zv wv ag d₁).trans
    (v.trans (light_iff W P hn ht hy d im se oi ji jk m xt yt).symm)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Shade
end
