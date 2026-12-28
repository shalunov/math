import IU1772GapsProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Rectangles
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (b₀ : Bank M D U A R) (hi : i ∈ D) (im : i ∈ M) (s : i ⊆ D)
    (sm : insert i i ∈ M) (inc : insert i i ⊆ D) (P : InternalForcing M)
    {G : Set b₀.forcing.Conditions}
local notation "Q₀" => Bank.left b₀ sm inc
local notation "H₀" => Bank.left b₀ im s
local notation "Gq" => Bank.project b₀ sm inc '' G
local notation "Gh" => Bank.project b₀ im s '' G
local notation "Gp" => MixedBank.projection b₀ hi P j G

theorem together_mem (g : Generic b₀.forcing G)
    (q : (Q₀).Conditions) (a : (H₀).Conditions) (p : P.Conditions)
    (l : a ∈ Gh) (r : p ∈ Gp) (v : a.val = part i U q.val)
    (z : pair i (pair j p.val) ∈ q.val) : q ∈ Gq := by
  obtain ⟨x,u,rfl⟩ := l
  obtain ⟨y,k,m⟩ := (projection_iff b₀ hi P).mp r
  obtain ⟨w,h,t,b⟩ := g.directed u k
  apply (b₀.project_generic sm inc g).upward (show b₀.project sm inc w ∈ Gq from ⟨_,h,rfl⟩)
  apply rel_pair.mpr
  refine ⟨(b₀.project sm inc w).property,q.property,?_⟩
  intro c cm d dm e em dw eq
  rcases mem_insert_iff.mp cm with ci|ci
  · subst c
    have a₁ := ((graph_iff.mp q.property).2.1.2 _ (mem_insert _ _)).unique eq z
    subst e
    exact (b₀.order_read.mp b).2.2 _ hi _ dm _ em (part_pair.mp dw).1 m
  have ex : pair c e ∈ (b₀.project im s x).val := v.symm ▸ part_pair.mpr ⟨eq,ci,em⟩
  exact (b₀.order_read.mp t).2.2 _ (s ci) _ dm _ em (part_pair.mp dw).1 (part_pair.mp ex).1

theorem break_mem (l : MixedBank.Link U A R i j P)
    (q : (Q₀).Conditions) (g : q ∈ Gq) :
    ∃ a ∈ Gh, ∃ p ∈ Gp, a.val = part i U q.val ∧ pair i (pair j p.val) ∈ q.val := by
  obtain ⟨x,u,rfl⟩ := g
  obtain ⟨p,m,v⟩ := (l.1 _).mp (b₀.read hi x).property
  refine ⟨b₀.project im s x,⟨_,u,rfl⟩,⟨p,m⟩,⟨_,⟨_,u,rfl⟩,v⟩,?_,?_⟩
  · change part i U x.val = part i U (part (insert i i) U x.val)
    apply ZFSet.ext
    intro y
    unfold part
    rw [mem_inter,mem_inter,mem_inter]
    refine ⟨fun h => ⟨⟨h.1,?_⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
    obtain ⟨k,t,r,b,rfl⟩ := mem_prod.mp h.2
    exact pair_mem_prod.mpr ⟨mem_insert_of_mem _ t,b⟩
  · have w := b₀.read_edge hi x
    have z := (fiber_iff.mp (b₀.read hi x).property).1
    rw [v] at w z
    exact part_pair.mpr ⟨w,mem_insert _ _,z⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Rectangles
end
