import IU1772ObservationsList
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Observations
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks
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


theorem pair_selection (h : Hyp M D L) (dn : D ∈ n) (id : j ∈ D)
    (c : Capacity M n t e) (ar : Arithmetic Np n t) (te : Next M t e)
    (re : Regular Np e) (idx : Indexed Np Cs) (al : Allocation M Np Cs n t i T)
    (shape : Shaped Cs) (um : U ∈ Np) (ds : DenseAt Cs Os U) (sub : i ⊆ e) :
    Matches S₁ t U := by
  have inc := ground_subset_extension P (B.basic.checkFragment P) g₀
  have V' := generic_space B g₀
  intro F fm fn
  obtain ⟨v,ev,vp⟩ := dense_list V' ar.tm S₁ idx um ds fm fn
  have parts (l) := shape _ (vp l).1
  choose r a b f eq using parts
  have live (l) : pair (pair (r l) (pair (a l) (b l))) (f l) ∈ Cs := eq l ▸ (vp l).1
  have cm (l) := ((is_live W P Q₀ d im B g₀ _).mp (live l)).1
  have sz (l) := (stage_iff d im sub).mp (cm l)
  have rm (l) := (pair_mem_prod.mp (sz l).1).1
  have z (l) : pair (a l) (b l) ∈ first M n t Y := (pair_mem_prod.mp (sz l).1).2
  have at' (l) := (rel_pair.mp (z l)).1
  have bf (l) := (rel_pair.mp (z l)).2.1
  have sb (l) := edge_short W h c.lower.idx c.lower.reg hy (z l)
  have sf (l) := (sz l).2.1
  have narrow (l) := read_narrow al (live l) (sz l).2.2.1
  have enc : Encoded Np (fun l => pair (pair (r l) (pair (a l) (b l))) (f l)) := by
    rw [← funext eq]
    exact ev
  obtain ⟨u,w⟩ := unpack V' ar.tm (inc (A₀).carrier_mem) (inc (short_ground d))
    (fun l => (sz l).1) sf enc
  have q := unpack V' ar.tm (inc P.carrier_mem) (inc (Q₀).carrier_mem) rm z u
  obtain ⟨ea,eb⟩ := unpack V' ar.tm (inc (short_mem W hn ht)) (inc hy.1) at' bf q.2
  obtain ⟨i,j,l,p⟩ := reflected_match W V' inc h c ar dn id at' sb sf narrow ea eb w te re
  obtain ⟨i₁,i₂,m,x,k⟩ := vp i
  obtain ⟨j₁,j₂,s,y,l'⟩ := vp j
  exact ⟨_,i.property,_,j.property,l,m,s,⟨_,i₁⟩,⟨_,j₁⟩,x,y,k,l',i₂,j₂,
    _,_,_,_,_,_,_,_,eq i,eq j,p⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Observations
end
