import IU891Sufficiency

/-! A single internally indexed roster of all random outputs, including
pairs from distinct target blocks, for the retained least allocation. -/
open IU16410 IU823FO IU881 Classical
open IU882 (Ultra Big big_congr)
open IU881.Freeze
noncomputable section
namespace IU891.Ordered
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {n i j k l : N M}
variable {p q x y B C E I a b R s t : M.obj} {W T : Word M} {w : Table M}
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000

def sites (T : Word M) :=
  IU881.cut M (cross M T.n.v M.omega) (fun x =>
    M.mem (first M x) T.tags ∧ M.mem (second M x) (read M T.indices (first M x)))

theorem sites_iff (T : Word M) (x : M.obj) :
    M.mem x (sites T) ↔ ∃ j t, T.site j t ∧ x = M.ordered j.v t := by
  have d := IU881.firstV (V.root M)
  rw [sites,mem_cut _ ((d.mem (V.const _)).and ((secondV (V.root M)).mem
    ((V.const T.indices).rd d))),mem_cross]
  constructor
  · rintro ⟨⟨a,t,ha,_,rfl⟩,b,c⟩
    rw [fst_pair] at b
    rw [fst_pair,snd_pair] at c
    exact ⟨⟨a,Slots.nat_sub T.n a ha⟩,t,⟨ha,b,c⟩,rfl⟩
  · rintro ⟨j,t,h,rfl⟩
    rw [fst_pair,snd_pair]
    exact ⟨⟨_,_,h.1,site_nat h,rfl⟩,h.2⟩

theorem site_in (h : T.site j t) : M.mem (M.ordered j.v t) (sites T) :=
  (sites_iff _ _).mpr ⟨_,_,h,rfl⟩

def parameters (T : Word M) :=
  graphOn M (sites T) (fun x => read M (read M T.params (first M x)) (second M x))
def projections (T : Word M) :=
  graphOn M (sites T) (fun x => position T.w T.n (asN M (first M x)) (second M x))

theorem parametersV (T : Word M) :
    V (base M) (fun x => read M (read M T.params (first M x)) (second M x)) :=
  ((V.const T.params).rd (IU881.firstV (V.root M))).rd (secondV (V.root M))

theorem projectionsV (T : Word M) :
    V (base M) (fun x => position T.w T.n (asN M (first M x)) (second M x)) :=
  vgraph (V.const _) (((V.last _).rd (Num.norm (IU881.firstV (V.root M))).up.v).rd
    (secondV (V.root M)).up)

theorem parameters_read (h : T.site j t) :
    param M (parameters T) (M.ordered j.v t) = T.par j t := by
  rw [param,parameters,rd_graph (parametersV T) (site_in h),fst_pair,snd_pair]
  rfl

theorem projections_read (h : T.site j t) :
    read M (projections T) (M.ordered j.v t) = position T.w T.n j t := by
  rw [projections,rd_graph (projectionsV T) (site_in h),fst_pair,snd_pair,asN_v]

theorem arrow_in {X Y f : M.obj} (m : Maps M X Y f) : M.mem f (arrows M X Y) := by
  have d : D (base M) (Maps M X Y) := by unfold Maps; fo
  rw [arrows,mem_cut _ d,M.power_spec]
  refine ⟨?_,m⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := (m.1 _).mp hx
  exact in_cross hy (m.2 _ hy)

theorem full_outputs (ad : AD M) (T : Word M) :
    Outputs M T.outcomes T.full (sites T) (parameters T) (projections T) := by
  refine ⟨maps_graph (parametersV T) ?_,maps_graph (projectionsV T) ?_,?_,?_⟩
  · intro x hx
    obtain ⟨j,t,h,rfl⟩ := (sites_iff _ _).mp hx
    rw [fst_pair,snd_pair]
    exact (T.random _ h.1 h.2.1).parameters.2.2 _ h.2.2
  · intro x hx
    obtain ⟨j,t,h,rfl⟩ := (sites_iff _ _).mp hx
    rw [fst_pair,snd_pair,asN_v]
    exact arrow_in (position_maps h.1 (T.random _ h.1 h.2.1) h.2.2)
  · intro x hx B _
    obtain ⟨j,t,h,rfl⟩ := (sites_iff _ _).mp hx
    rw [projections_read h,parameters_read h]
    exact selected_single h B
  · intro x y hx hy ne
    obtain ⟨i,s,h,rfl⟩ := (sites_iff _ _).mp hx
    obtain ⟨j,t,g,rfl⟩ := (sites_iff _ _).mp hy
    rw [projections_read h,projections_read g,parameters_read h,parameters_read g]
    exact ⟨_,_,selected_independent ad h g ne⟩

end IU891.Ordered
