import IU1772CropLegal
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
include o in
theorem crop_bound (reps : ∀ j (je : j ∈ e), let Q := Prefix.stage d (W.down d.em je)
      ∃ N : Code P, wire M (prod t t) Q.carrier R j = pull M (prod t t) Q.carrier
        (lifted W P Q₀ n t (heights P B ht N)))
    (zm : Z ∈ M) (oz : OrdinalSet Z)
    (m : p₁ ∈ C₁) (h : Supported d im s p₁) (pa : touch f t ⊆ a) :
    b₁ ∈ C₁ ∧
    Supported d im s b₁ ∧ touch (strip e t f Z) t ⊆ a ∩ Z ∧
    Under b₁ Z ∧ pair p₁ b₁ ∈ O₁ ∧
    ∀ r ∈ C₁, Under r Z → pair p₁ r ∈ O₁ → pair b₁ r ∈ O₁ := by
  have k := crop_legal W P hn ht hy d im B s o reps zm oz m h pa
  refine ⟨k,?_,?_,?_,crop_below W P hn ht hy d im zm m k,?_⟩
  · intro a' f' eq j ji K jk Q x hx z hz u y hy' w hw v wz
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    obtain ⟨r,l,bound,sign,below⟩ :=
      h _ _ rfl _ ji K jk x hx z hz (strip_sub u) y hy' w hw (strip_sub v) wz
    have old : r ∈ C₁ := (rel_pair.mp below).2.1
    exact ⟨_,l,bound,sign,retain W P hn ht hy d im m k old below
      (under_mono (oz.1 _ (strip_target u)) bound)⟩
  · intro z u
    obtain ⟨zt,v,vs,j,c,rfl,x,y,rfl,rfl⟩ := mem_sep.mp u
    exact mem_inter.mpr ⟨pa (touches (strip_sub vs) zt),strip_target vs⟩
  · refine field_pair.mpr ⟨field_pair.mpr (field_pair.mpr
      (fun _ l => (mem_inter.mp l).2)),?_⟩
    intro x l
    obtain ⟨i,_,y,n,rfl⟩ := mem_prod.mp (mem_inter.mp l).2
    obtain ⟨z,_,w,v,rfl⟩ := mem_prod.mp n
    exact field_pair.mpr (field_pair.mpr v)
  exact fun _ l u lr => retain W P hn ht hy d im m k l lr u
end MixedBV.Ground.Relative.Native.Signed.Fusion.Crop
end
