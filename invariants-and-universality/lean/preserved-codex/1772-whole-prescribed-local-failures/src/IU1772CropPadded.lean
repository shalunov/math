import IU1772CropBound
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
variable (s : i ⊆ e) (o : OrdinalSet i)

theorem supported_pad (m : p₁ ∈ C₁) (h : Supported d im s p₁)
    (k : pair c f ∈ C₁) (l : pair (pair c f) p₁ ∈ O₁) :
    Supported d im s (pair c f) := by
  intro a' f' eq j ji K jk Q x hx z hz u y hy' w hw v wz
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  obtain ⟨r,l',b',sign,below⟩ := h _ _ rfl _ ji K jk x hx z hz u y hy' w hw v wz
  have r' : r ∈ C₁ := (rel_pair.mp below).2.1
  exact ⟨_,l',b',sign,(Q₁).trans (p := ⟨_,k⟩) (q := ⟨_,m⟩) (r := ⟨_,r'⟩) l below⟩

include o in
theorem padded (idx : Indexed M n)
    (ds : DenseAt (S₁).carrier (S₁).orderCode (roster d im))
    (sup : ∀ p ∈ (S₁).carrier, p ∈ roster d im → Supported d im s p) (q : (S₁).Conditions) :
    ∃ p a b f, let r := pair (pair p (pair a b)) f
               r ∈ (S₁).carrier ∧ pair r q.val ∈ (S₁).orderCode ∧
                 touch f t ⊆ a ∧ Supported d im s r := by
  obtain ⟨r,k,l,rm⟩ := ds _ q.property
  have h := sup _ k rm
  obtain ⟨m,live⟩ := (is_live W P Q₀ d im B g₀ _).mp k
  obtain ⟨u,um,f,_,rfl⟩ := mem_prod.mp (Prefix.bounded d m)
  obtain ⟨p,_,a,b,_,rfl⟩ := decompose W P hn ht hy um
  obtain ⟨g,gv,gl⟩ := pad W P hn ht hy d im s o idx m
  have pp := field_pair.mp (field_pair.mp live)
  have v := (is_live W P Q₀ d im B g₀ _).mpr ⟨gv,
    ⟨_,_,rfl,_,_,rfl,pp⟩⟩
  have u' := (slice_le W P Q₀ d im B g₀ v k).mpr gl
  exact ⟨p,_,g,f,v,(S₁).trans (p := ⟨_,v⟩) (q := ⟨_,k⟩) (r := q) u' l,
    fun _ l => mem_union.mpr (.inr l),supported_pad W P hn ht hy d im s m h gv gl⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Crop
end
