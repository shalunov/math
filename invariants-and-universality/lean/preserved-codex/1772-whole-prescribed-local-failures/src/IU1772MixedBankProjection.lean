import IU1772MixedBankBank
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.MixedBank
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (b₀ : Bank M D U A R) (hi : i ∈ D) (P : InternalForcing M)

def projection (j : ZFSet.{u}) (G : Set b₀.forcing.Conditions) : Set P.Conditions :=
  {p | ∃ q ∈ b₀.read hi '' G, q.val = pair j p.val}

theorem projection_iff {G : Set b₀.forcing.Conditions} {p : P.Conditions} :
    p ∈ projection b₀ hi P j G ↔ ∃ q ∈ G, pair i (pair j p.val) ∈ q.val := by
  constructor
  · rintro ⟨_,⟨q,k,rfl⟩,e⟩
    exact ⟨q,k,e ▸ b₀.read_edge hi q⟩
  rintro ⟨q,k,e⟩
  exact ⟨_,⟨q,k,rfl⟩,((graph_iff.mp q.property).2.1.2 i hi).unique (b₀.read_edge hi q) e⟩

theorem link_order (l : Link U A R i j P) (xa : x ∈ P.carrier) (ya : y ∈ P.carrier) :
    pair (pair j x) (pair j y) ∈ (b₀.site hi).orderCode ↔ pair x y ∈ P.orderCode := by
  have e := l.1
  exact rel_pair.trans ((and_iff_right ((e _).mpr ⟨x,xa,rfl⟩)).trans
    ((and_iff_right ((e _).mpr ⟨y,ya,rfl⟩)).trans (l.2 x xa y ya)))

theorem projection_generic (jm : j ∈ M) (l : Link U A R i j P)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G) :
    Generic P (projection b₀ hi P j G) := by
  have h := b₀.site_generic hi g
  have r {x y} := link_order (x := x) (y := y) b₀ hi P l
  constructor
  · obtain ⟨a,m⟩ := h.nonempty
    obtain ⟨x,k,e⟩ := (l.1 _).mp a.property
    exact ⟨⟨x,k⟩,a,m,e⟩
  · rintro x y ⟨a,k,u⟩ ⟨b,m,v⟩
    obtain ⟨c,t,e,f⟩ := h.directed k m
    obtain ⟨z,n,w⟩ := (l.1 _).mp c.property
    unfold InternalForcing.le at e f
    rw [w,u] at e
    rw [w,v] at f
    exact ⟨⟨z,n⟩,⟨c,t,w⟩,(r n x.property).mp e,(r n y.property).mp f⟩
  · rintro x y ⟨a,k,u⟩ e
    refine ⟨⟨_,(l.1 _).mpr ⟨_,y.property,rfl⟩⟩,h.upward k ?_,rfl⟩
    unfold InternalForcing.le
    rw [u]
    exact (r x.property y.property).mpr e
  intro C m sub dense
  have cm := b₀.space.prod (singleton_mem b₀.space jm) m
  have s : prod {j} C ⊆ (b₀.site hi).carrier := by
    intro x k
    obtain ⟨a,w,y,v,rfl⟩ := mem_prod.mp k
    exact (l.1 _).mpr ⟨y,sub v,by rw [mem_singleton.mp w]⟩
  have d (a : (b₀.site hi).Conditions) : ∃ b, (b₀.site hi).le b a ∧ b.val ∈ prod {j} C := by
    obtain ⟨x,k,u⟩ := (l.1 _).mp a.property
    obtain ⟨y,e,w⟩ := dense ⟨x,k⟩
    refine ⟨⟨_,(l.1 _).mpr ⟨_,y.property,rfl⟩⟩,?_,pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,w⟩⟩
    unfold InternalForcing.le
    rw [u]
    exact (r y.property k).mpr e
  obtain ⟨p,k,v⟩ := h.meets cm s d
  obtain ⟨a,u,y,w,e⟩ := mem_prod.mp v
  rw [mem_singleton.mp u] at e
  exact ⟨⟨_,sub w⟩,⟨p,k,e⟩,w⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.MixedBank
end
