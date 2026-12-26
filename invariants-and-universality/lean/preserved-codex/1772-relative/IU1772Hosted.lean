import IU1772Reservoir
/-! Set-coded family pools for arbitrary named indices and vertices. Every family in the model has a bound because transitive covers transfer to the extension. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative
open IUActualGroundForcing ZFSet
variable {M : ZFSet.{u}} (P : InternalForcing M)


def Bound (N I F A : ZFSet.{u}) :=
  ∀ i ∈ I, ∀ X ∈ N, ∀ D ∈ N, At N F i X D → X ⊆ A

def Cover (x T : ZFSet.{u}) := x ∈ T ∧ ∀ y ∈ T, ∀ z ∈ y, z ∈ T

variable {P} (B : GroundZF M) {G : Set P.Conditions}

include B in
theorem cover_name (a : Code P) :
    ∃ b : Code P, ∀ {G : Set P.Conditions}, Generic P G → Cover (a.get G) (b.get G) := by
  have base := B.basic.checkFragment P
  obtain ⟨T,hT,ht,tr⟩ := transitiveCover P base a.inside
  obtain ⟨D,hD,hd⟩ := cut P B hT (.cert (.const P.carrier_mem) .arg)
  have her : HereditaryName P (prod D P.carrier) := by
    apply (hereditaryName_iff P _).mpr
    intro e he
    obtain ⟨y,hy,p,hp,rfl⟩ := mem_prod.mp he
    exact ⟨y,⟨p,hp⟩,rfl,(certified P B (P.down hD hy)).mp ((hd _).mp hy).2⟩
  let b : Code P := ⟨_,base.prod hD P.carrier_mem,her⟩
  refine ⟨b,fun {G} hG => ?_⟩
  have inside {x} (hx : x ∈ T) (hn : HereditaryName P x) : val P G x ∈ b.get G := by
    obtain ⟨p,hp⟩ := hG.nonempty
    have h := (hd _).mpr ⟨hx,(certified P B (P.down hT hx)).mpr hn⟩
    exact (mem_val P G _ _).mpr ⟨x,p,pair_mem_prod.mpr ⟨h,p.property⟩,hp,rfl⟩
  refine ⟨inside ht a.hereditary,?_⟩
  intro y hy z hz
  obtain ⟨Y,p,ey,_,rfl⟩ := (mem_val P G b.raw _).mp hy
  obtain ⟨x,q,ex,_,rfl⟩ := (mem_val P G Y _).mp hz
  have yt := ((hd Y).mp (pair_mem_prod.mp ey).1).1
  exact inside (tr _ (tr _ (tr _ yt _ ex) _ (mem_insert _ _)) _ (mem_singleton.mpr rfl))
    (hereditary_child P (hereditary_child P her ey) ex)

theorem Cover.bound {N I F A : ZFSet.{u}} (h : Cover F A) : Bound N I F A := by
  rintro i _ X _ D _ ⟨g,_,rfl,he⟩ x hx
  have pair_mem : pair X D ∈ A :=
    h.2 _ (h.2 _ (h.2 _ h.1 _ he) _ (mem_pair.mpr (.inr rfl))) _ (mem_pair.mpr (.inr rfl))
  have Xmem := h.2 _ (h.2 _ pair_mem _ (mem_insert _ _)) _ (mem_singleton.mpr rfl)
  exact h.2 X Xmem x hx

theorem Host.simple {N r X D : ZFSet.{u}} {k : Kind} (h : Host N k r X D) : Simple X D := by
  cases k with
  | unrestricted | bipartite => exact h.1
  | ordinary | valency => exact h.1.1
  | forest => exact h.1.1.1

namespace Code

def graphs (A : Code P) : Code P :=
  cross B (power B A) (power B (cross B A A))

variable (k : Kind) (r I A : Code P)

theorem graphs_get (hG : Generic P G) (X D : ZFSet.{u}) :
    pair X D ∈ (graphs B A).get G ↔
      (X ∈ extension P G ∧ X ⊆ A.get G) ∧
      (D ∈ extension P G ∧ D ⊆ prod (A.get G) (A.get G)) := by
  rw [graphs,cross_get B _ _ hG,pair_mem_prod,(power_get B _ hG).2,
    (power_get B _ hG).2,cross_get B _ _ hG]

def hosted : Code P := pick B r I (seq B I (graphs B A)) (hostsCode (ground_space P B) k)
def winning : Code P := pick B r I (seq B I (graphs B A)) (coversCode (ground_space P B) k)

theorem seq_hosted (hG : Generic P G) {F : ZFSet.{u}}
    (h : Hosts (extension P G) k (r.get G) (I.get G) F) :
    IsFunc (I.get G) ((graphs B A).get G) F ↔ Bound (extension P G) (I.get G) F (A.get G) := by
  obtain ⟨⟨C,_,s⟩,entries⟩ := h
  constructor
  · rintro hf i _ X _ D _ ⟨_,_,rfl,he⟩
    exact (((graphs_get B A hG X D).mp (pair_mem_prod.mp (hf.1 he)).2).1).2
  intro b
  refine ⟨?_,s.2⟩
  intro z hz
  obtain ⟨i,hi,g,_,rfl⟩ := mem_prod.mp (s.1 hz)
  obtain ⟨X,hx,D,hd,⟨_,hg,rfl,he⟩,good⟩ := entries i hi
  have sub := b i hi X hx D hd ⟨_,hg,rfl,he⟩
  rw [(s.2 i hi).unique hz he,pair_mem_prod,graphs_get B A hG]
  refine ⟨hi,⟨hx,sub⟩,hd,?_⟩
  intro e he'
  obtain ⟨x,ex,y,ey,rfl⟩ := good.simple.1 e he'
  exact pair_mem_prod.mpr ⟨sub ex,sub ey⟩

theorem hosted_get (hG : Generic P G) (F : ZFSet.{u}) :
    F ∈ (hosted B k r I A).get G ↔ F ∈ extension P G ∧
      Hosts (extension P G) k (r.get G) (I.get G) F ∧
      Bound (extension P G) (I.get G) F (A.get G) := by
  rw [hosted,pick_get B _ _ _ _ hG,(seq_get B _ _ hG).2]
  have spec (h : F ∈ extension P G) := hosts_spec (ground_space P B) (generic_space B hG) k
    ((two (r.mem G) (I.mem G)).cons h)
  constructor
  · rintro ⟨⟨hf,funF⟩,d⟩
    have hosts := (spec hf).mp d
    exact ⟨hf,hosts,(seq_hosted B k r I A hG hosts).mp funF⟩
  · rintro ⟨hf,hosts,b⟩
    exact ⟨⟨hf,(seq_hosted B k r I A hG hosts).mpr b⟩,(spec hf).mpr hosts⟩

theorem winning_get (hG : Generic P G) (F : ZFSet.{u}) :
    F ∈ (winning B k r I A).get G ↔ F ∈ extension P G ∧
      Covers (extension P G) k (r.get G) (I.get G) F ∧
      Bound (extension P G) (I.get G) F (A.get G) := by
  rw [winning,pick_get B _ _ _ _ hG,(seq_get B _ _ hG).2]
  have spec (h : F ∈ extension P G) := covers_spec (ground_space P B) (generic_space B hG) k
    ((two (r.mem G) (I.mem G)).cons h)
  constructor
  · rintro ⟨⟨hf,funF⟩,d⟩
    have wins := (spec hf).mp d
    exact ⟨hf,wins,(seq_hosted B k r I A hG wins.1).mp funF⟩
  · rintro ⟨hf,wins,b⟩
    exact ⟨⟨hf,(seq_hosted B k r I A hG wins.1).mpr b⟩,(spec hf).mpr wins⟩

include B in
theorem all_families (hG : Generic P G) (F : ZFSet.{u}) :
    F ∈ extension P G ∧ Covers (extension P G) k (r.get G) (I.get G) F ↔
      ∃ A : Code P, F ∈ (winning B k r I A).get G := by
  constructor
  · rintro ⟨hf,ok⟩
    obtain ⟨x,hx,nx,rfl⟩ := (mem_extension P G F).mp hf
    obtain ⟨a,ha⟩ := cover_name B (⟨x,hx,nx⟩ : Code P)
    exact ⟨a,(winning_get B k r I a hG _).mpr ⟨hf,ok,(ha hG).bound⟩⟩
  · rintro ⟨a,h⟩
    have t := (winning_get B k r I a hG _).mp h
    exact ⟨t.1,t.2.1⟩

end Code

end MixedBV.Ground.Relative
end
