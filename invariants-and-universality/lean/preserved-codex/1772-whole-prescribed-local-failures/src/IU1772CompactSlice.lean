import IU1772CompactLower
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

theorem slice_lower (s : i ⊆ e) (o : OrdinalSet i)
    (idx : Indexed M P.carrier) (pc : ClosedAt P n) (cc : ClosedAt Q₁ n)
    (hi : I ∈ n)
    (m : ∀ k, data₁ k ∈ (S₁).carrier) (ev : Encoded Np data₁)
    (cmp : ∀ k l, pair (data₁ k) (data₁ l) ∈ (S₁).orderCode ∨
      pair (data₁ l) (data₁ k) ∈ (S₁).orderCode) :
    ∃ p a b f, let x := pair (pair p (pair a b)) f
               x ∈ (S₁).carrier ∧ (∀ k, pair x (data₁ k) ∈ (S₁).orderCode) ∧
                 Merged α a ∧ Merged φ f := by
  have im' := W.down hn hi
  have inc := ground_subset_extension P (B.basic.checkFragment P) g₀
  have ns := no_short B hn d.reg.1.1 idx pc g₀
  have live (k) := (is_live W P Q₀ d im B g₀ _).mp (m k)
  have raw (k) := (live k).1
  have code := coded_back (generic_space B g₀) inc ns hn hi (Q₁).carrier_mem ev raw
  have cmp' (k l) := (cmp k l).imp
    (slice_le W P Q₀ d im B g₀ (m k) (m l)).mp (slice_le W P Q₀ d im B g₀ (m l) (m k)).mp
  obtain ⟨q,l⟩ := cc I hi (fun k => ⟨_,raw k⟩) code cmp'
  obtain ⟨a',a'm,f,fm,eq⟩ := mem_prod.mp (Prefix.bounded d q.property)
  obtain ⟨p,_,a,b,_,e'⟩ := decompose W P hn ht hy a'm
  subst a'
  have qm : pair (pair p (pair a b)) f ∈ C₁ := eq ▸ q.property
  have lb (k) : pair (pair (pair p (pair a b)) f) (data₁ k) ∈ O₁ := by
    rw [← eq]
    exact l k
  obtain ⟨prep,vertices,marks⟩ := coordinates W P hn ht hy d im π α β φ im' raw code
  have inG (k) : π k ∈ G := by
    have pp := field_pair.mp (field_pair.mp (live k).2)
    exact (mem_filterSet P G (π k)).mp pp
  obtain ⟨r,rg,rl⟩ := filter_bound W hn d.reg.1.1 idx pc g₀ hi π prep inG
  have pl (k) := extract W P hn ht hy d im (raw k)
  obtain ⟨Z,zm,za⟩ := Encoded.merge W im' ht vertices
    (fun k => ((first_iff hy).mp (pl k).2.1).1)
  obtain ⟨U,um,uf⟩ := Encoded.merge W im' (W.prod d.em (letters_mem W ht)) marks
    (fun k => (short_iff.mp (pl k).2.2).1)
  obtain ⟨v,m',all⟩ := exact_lower W P hn ht hy d im π α β φ s o raw cmp' qm lb r rl zm za um uf
  have hm := (is_live W P Q₀ d im B g₀ _).mpr ⟨m',⟨_,_,rfl,_,_,rfl,(mem_filterSet P G r).mpr rg⟩⟩
  exact ⟨_,_,_,_,hm,fun k => (slice_le W P Q₀ d im B g₀ hm (m k)).mpr (all k),za,uf⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Compact
end
