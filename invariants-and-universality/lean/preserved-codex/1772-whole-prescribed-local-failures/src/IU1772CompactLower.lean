import IU1772CompactFloor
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
variable (π : El I → P.Conditions) (α β φ : El I → ZFSet.{u})
local notation "data₀" => fun k => pair (Subtype.val (π k)) (pair (α k) (β k))
local notation "data₁" => fun k => pair (pair (Subtype.val (π k)) (pair (α k) (β k))) (φ k)

theorem exact_lower (s : i ⊆ e) (o : OrdinalSet i)
    (m : ∀ k, data₁ k ∈ C₁) (cmp : ∀ k l, pair (data₁ k) (data₁ l) ∈ O₁ ∨
      pair (data₁ l) (data₁ k) ∈ O₁)
    (q : p₁ ∈ C₁) (le : ∀ k, pair p₁ (data₁ k) ∈ O₁)
    (r : P.Conditions) (rl : ∀ k, P.le r (π k))
    (zm : Z ∈ M) (za : Merged α Z) (um : U ∈ M) (uf : Merged φ U) :
    ∃ v, let x := pair (pair r.val (pair Z v)) U
         x ∈ C₁ ∧ ∀ k, pair x (data₁ k) ∈ O₁ := by
  obtain ⟨cp,sm,y,_⟩ := (stage_iff d im s).mp q
  have mb (k) := (pair_mem_prod.mp (Prefix.bounded d (m k))).1
  have b' := (pair_mem_prod.mp (crop_graph W P hn ht hy zm cp).1).2
  have subgraph (k) := (stage_order d q (m k)).mp (le k)
  have e : a ∩ Z = Z := by
    apply ZFSet.ext
    intro z
    refine ⟨fun h => (mem_inter.mp h).2,?_⟩
    intro h
    obtain ⟨k,l⟩ := (za _).mp h
    exact mem_inter.mpr ⟨(restrict_graph W P hn ht hy cp (mb k) (subgraph k).1).1 l,h⟩
  rw [e] at b'
  have ca : pair r.val (pair Z (links a b Z)) ∈ C₀ := pair_mem_prod.mpr ⟨r.property,b'⟩
  have lift (k) : pair (pair r.val (pair Z (links a b Z))) (data₀ k) ∈ O₀ := by
    have l := graph_floor W P hn ht hy zm cp (mb k) (subgraph k).1
      (fun _ v => (za _).mpr ⟨k,v⟩) r.property (rl k)
    rw [e] at l
    exact l
  have sub : U ⊆ f := by
    intro x l
    obtain ⟨k,v⟩ := (uf _).mp l
    exact (subgraph k).2 v
  have inc (k) : φ k ⊆ U := fun _ l => (uf _).mpr ⟨k,l⟩
  have ok : pair (pair r.val (pair Z (links a b Z))) U ∈ C₁ := by
    have z := short_iff.mp sm
    refine assemble d s o ca (short_iff.mpr ⟨fun _ l => z.1 (sub l),um,
      small_sub W hn z.2.2 um sub⟩) (fun _ l => y (sub l)) ?_
    intro j _ x _ hx y _ hy
    obtain ⟨k,v⟩ := (uf _).mp hx
    obtain ⟨l,w⟩ := (uf _).mp hy
    rcases cmp k l with t|t
    · exact ⟨_,_,m k,lift k,inc k,v,((stage_order d (m k) (m l)).mp t).2 w⟩
    exact ⟨_,_,m l,lift l,inc l,((stage_order d (m l) (m k)).mp t).2 v,w⟩
  exact ⟨_,ok,fun k => (stage_order d ok (m k)).mpr ⟨lift k,inc k⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Compact
end
