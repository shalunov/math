import IU332Onto
open IU16410 IU823FO IU311Internal
noncomputable section
namespace IU332AD
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000

/-- A partial function on omega. Absent entries are blanks, with no reserved
value in the arbitrary host Y. -/
def Lists (M : Model.{u}) (p F : M.obj) :=
  (∃ d, M.sub d M.omega ∧ On M d p) ∧
  ∀ y, M.mem y F ↔ ∃ i : N M, M.mem (M.ordered i.v y) p
def Same (M : Model.{u}) (p q : M.obj) :=
  ∀ y, (∃ i : N M, M.mem (M.ordered i.v y) p) ↔ ∃ j : N M, M.mem (M.ordered j.v y) q
def Codes (M : Model.{u}) (Y : M.obj) :=
  cut M (GraphBound M M.omega Y) fun p => ∃ F, M.mem F (Families M Y) ∧ Lists M p F
def image (M : Model.{u}) (Y p : M.obj) :=
  cut M Y fun y => ∃ i : N M, M.mem (M.ordered i.v y) p

variable {Y Z F G p q C : M.obj}
theorem enum_lists (e : Enum M p F) : Lists M p F := by
  refine ⟨⟨_,fun _ m => m,e.1⟩,fun y => (e.2 y).trans ⟨?_,?_⟩⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(e.1 _).mpr ⟨i.v,i.ok,rfl⟩⟩
  · rintro ⟨i,m⟩
    obtain ⟨k,hk,e'⟩ := (e.1 _).mp m
    exact ⟨⟨k,hk⟩,(op_inj e').2.symm⟩

theorem lists_unique (a : Lists M p F) (b : Lists M q G) (e : Same M p q) : F = G :=
  M.ext _ _ fun x => (a.2 x).trans ((e x).trans (b.2 x).symm)

theorem image_eq (u : Unordered M Y F) (a : Lists M p F) : image M Y p = F := by
  apply M.ext
  intro x
  unfold image
  rw [mem_cut _ (by adfo)]
  exact ⟨fun h => (a.2 _).mpr h.2,fun h => ⟨u.1 _ h,(a.2 _).mp h⟩⟩

theorem memCodes (Y p : M.obj) :
    M.mem p (Codes M Y) ↔ ∃ F, Unordered M Y F ∧ Lists M p F := by
  unfold Codes
  rw [mem_cut _ (by unfold Lists; adfo)]
  constructor
  · rintro ⟨_,F,m,a⟩
    exact ⟨F,(memFam _ _).mp m,a⟩
  rintro ⟨F,u,a⟩
  refine ⟨?_,F,(memFam _ _).mpr u,a⟩
  obtain ⟨d,sub,on⟩ := a.1
  apply (M.power_spec _ _).mpr
  intro t ht
  obtain ⟨i,hi,rfl⟩ := (on _).mp ht
  have v := (a.2 _).mpr ⟨⟨i,sub _ hi⟩,(on _).mpr ⟨i,hi,rfl⟩⟩
  have l := (plus_mem M M.omega Y _).mpr (.inl (sub i hi))
  have r := (plus_mem M M.omega Y _).mpr (.inr (u.1 _ v))
  apply (M.power_spec _ _).mpr
  intro s hs
  rcases (M.pair_spec _ _ _).mp hs with rfl|rfl <;>
    apply (M.power_spec _ _).mpr <;> intro z hz <;>
    rcases (M.pair_spec _ _ _).mp hz with rfl|rfl <;> assumption

def Lift (M : Model.{u}) (Y Z C L : M.obj) :=
  On M (Codes M Y) L ∧
  (∀ p, M.mem p (Codes M Y) → M.mem (read M L p) Z) ∧
  (∀ F p, Unordered M Y F → Lists M p F → read M L p = read M C F) ∧
  ∀ p q, M.mem p (Codes M Y) → M.mem q (Codes M Y) → Same M p q →
    read M L p = read M L q

theorem lift_exists (ran : ∀ F, Unordered M Y F → M.mem (read M C F) Z) :
    ∃ L, Lift M Y Z C L := by
  obtain ⟨L,on,eq⟩ := map_exists (Codes M Y) (f:=fun p => read M C (image M Y p))
    (by unfold image; adfo)
  have readback (F p) (u : Unordered M Y F) (a : Lists M p F) : read M L p = read M C F := by
    rw [eq p ((memCodes _ _).mpr ⟨F,u,a⟩),image_eq u a]
  refine ⟨L,on,?_,readback,?_⟩
  · intro p ok
    obtain ⟨F,u,a⟩ := (memCodes _ _).mp ok
    rw [readback F p u a]
    exact ran F u
  intro p q hp hq s
  obtain ⟨F,u,a⟩ := (memCodes _ _).mp hp
  obtain ⟨G,v,b⟩ := (memCodes _ _).mp hq
  rw [readback F p u a,readback G q v b,lists_unique a b s]

end IU332AD
