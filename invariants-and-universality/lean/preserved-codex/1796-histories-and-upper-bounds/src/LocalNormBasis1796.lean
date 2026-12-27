import NormOpens1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G : GroupCode M) {Q R f d t b : M.obj}

theorem LocalNorm.refine (g : LocalNorm G Q R f d t b) {x} (hx : M.mem x G.carrier)
    (r : Radius M) :
    ∃ U, M.mem U t ∧ M.mem x U ∧ ∀ y, M.mem y U → M.mem (frac r) (M.app d (difference G x y)) := by
  obtain ⟨n,k,c,w⟩ := g
  obtain ⟨a,h,l⟩ : ∃ a : Radius M, a.le r ∧ a.le c := by
    rcases radius_le_total r c with p|p
    · exact ⟨r,radius_self _,p⟩
    exact ⟨c,p,radius_self _⟩
  obtain ⟨U,u,j⟩ := k.balls _ hx a
  refine ⟨U,u,(j _).mpr ⟨hx,k.diag _ hx _⟩,?_⟩
  intro y hy
  obtain ⟨z,p⟩ := (j _).mp hy
  exact (n.cut G (delta_mem G hx z)).upper _ _ h ((w x y hx z a l).mp p)

theorem LocalNorm.opens (g : LocalNorm G Q R f d t b) : NormTopology G d t := by
  intro U
  constructor
  · intro h
    exact ⟨g.2.1.top.subsets _ h,fun _ v => g.basis G h v⟩
  rintro ⟨l,k⟩
  apply open_if_local G g.2.1.top
  intro x hx
  obtain ⟨r,w⟩ := k x hx
  obtain ⟨V,u,p,c⟩ := g.refine G (l _ hx) r
  exact ⟨V,u,p,fun y hy => w _ (g.2.1.top.subsets _ u _ hy) (c _ hy)⟩

theorem norm_unique {u} (g : NormTopology G d t) (h : NormTopology G d u) : t = u :=
  M.laws.ext t u (fun x => (g x).trans (h x).symm)

theorem norm_additive {s : ScalarSystem M} {S A m J p i Y}
    (cp : M.CountablePower M.K) (a : EligibleReal s S A m J p i G Y d) :
    ∃ t b, LocalNorm G s.Q s.R s.f d t b ∧ MetricClass M Abelian G t := by
  obtain ⟨n,_,den,_⟩ := a
  obtain ⟨t,b,h⟩ := local_at G n.norm n.abelian n.definite
  exact ⟨t,b,h,metrizable_gauge G h.2.1,
    weight_small G M.laws.K_spec.1 h.2.1 (density_size G cp n.norm n.definite n.abelian den),
    n.abelian⟩

end IU1796.History
