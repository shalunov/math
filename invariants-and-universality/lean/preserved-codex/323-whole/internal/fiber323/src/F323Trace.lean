import F323Sample
open IU16410 IU823FO Classical CE321
noncomputable section
namespace Fiber323
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k : Γ → M.obj} {a b c x y z n w v e S U i t R B d₀ : M.obj}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000


def signs (M : Model.{u}) (n w a : M.obj) :=
  cut M n fun i => M.mem (read M w i) a

def traces (M : Model.{u}) (n F : M.obj) :=
  cut M (IU323.C M) fun z => ∃ w a, Good M n (M.sUnion F) w ∧ M.mem a F ∧
    z = IU323.zip M (scan M n w) (signs M n w a)

theorem signsAt : M.mem i (signs M n w a) ↔ M.mem i n ∧ M.mem (read M w i) a :=
  mem_cut _ (p:=fun i => M.mem (read M w i) a) (by qo) _

theorem signsPow (n w a : M.obj) : M.mem (signs M n w a) (M.power n) :=
  (M.power_spec _ _).mpr fun _ h => (signsAt.mp h).1

theorem signsC (s : M.sub n M.omega) (w a : M.obj) : M.mem (signs M n w a) (IU323.C M) :=
  (M.power_spec _ _).mpr fun _ h => s _ (signsAt.mp h).1

macro "trFO" : tactic => `(tactic| repeat' first | qstep | with_reducible apply dscan | with_reducible apply IU323.vzip)

theorem dtraces (n : M.obj) : V (base M) (traces M n) := by
  unfold traces IU323.C Good signs; trFO

theorem traceAt {F : M.obj} : M.mem z (traces M n F) ↔
    ∃ w a, Good M n (M.sUnion F) w ∧ M.mem a F ∧
      z = IU323.zip M (scan M n w) (signs M n w a) := by
  unfold traces; rw [mem_cut _ (by unfold Good signs; trFO)]
  exact ⟨And.right,fun h => ⟨by obtain ⟨_,_,_,_,rfl⟩ := h; exact IU323.zipC _ _,h⟩⟩

def pool (M : Model.{u}) (n U : M.obj) :=
  IU323.rect M (img M (samples M n U) (scan M n)) (M.power n)

theorem poolCount (s : Small M n) (c : IU323.Count M U) : IU323.Count M (pool M n U) := by
  apply (IU323.rectSmall _ (cnt s.power)).2
  obtain ⟨L,l⟩ := sampleCount s c
  apply IU323.counted (F:=fun x => scan M n (read M L x)) (by trFO)
  intro z hz
  obtain ⟨w,hw,rfl⟩ := (mem_img _ (f:=scan M n) (by trFO) _).mp hz
  obtain ⟨i,rfl⟩ := l _ hw
  exact ⟨i,rfl⟩

theorem inPool (n F : M.obj) : M.sub (traces M n F) (pool M n (M.sUnion F)) := by
  intro z hz
  obtain ⟨w,a,h,_,rfl⟩ := traceAt.mp hz
  exact IU323.memRect.mpr ⟨_,_,(mem_img _ (f:=scan M n) (by trFO) _).mpr
    ⟨_,sample.mpr h,rfl⟩,signsPow _ _ _,rfl⟩

theorem hitTrace (s : M.sub n M.omega) (p : IU323.Small M (supp M n w))
    (q : IU323.Small M (supp M n v)) (h : traces M n (rows M n w) = traces M n (rows M n v))
    (d : Good M n (supp M n w) t) (ha : M.mem a (rows M n w)) :
    Good M n (supp M n v) t ∧ ∃ b, M.mem b (rows M n v) ∧ signs M n t a = signs M n t b := by
  have hz : M.mem (IU323.zip M (scan M n t) (signs M n t a)) (traces M n (rows M n w)) :=
    traceAt.mpr ⟨_,_,d,ha,rfl⟩
  rw [h] at hz
  obtain ⟨l,b,hl,hb,e⟩ := traceAt.mp hz
  obtain ⟨r,j⟩ := IU323.zip_inj (scanC _ _) (signsC s _ _) (scanC _ _) (signsC s _ _) e
  have a₁ : Good M n (IU323.C M) t := ⟨d.1,fun i hi => p.1 _ (d.2 i hi)⟩
  have b₁ : Good M n (IU323.C M) l := ⟨hl.1,fun i hi => q.1 _ (hl.2 i hi)⟩
  obtain rfl := scanInj s a₁ b₁ r
  exact ⟨hl,b,hb,j⟩

theorem traceSupport (s : M.sub n M.omega) (p : IU323.Small M (supp M n w))
    (q : IU323.Small M (supp M n v)) (h : traces M n (rows M n w) = traces M n (rows M n v)) :
    M.sub (supp M n w) (supp M n v) := by
  intro z hz
  obtain ⟨i,hi,_⟩ := inSupp.mp hz
  have d : V (base M) (fun _ => z) := V.const _
  have g : Good M n (supp M n w) (graph M n (fun _ => z)) :=
    ⟨graph_canon _ d,fun j hj => by rw [read_graph d hj]; exact hz⟩
  have k := (hitTrace s p q h g (memRows.mpr ⟨i,hi,rfl⟩)).1.2 i hi
  rwa [read_graph d hi] at k

theorem traceRows (s : Small M n) (r : M.sub n M.omega) (p : Tuple M n w) (q : Tuple M n v)
    (h : traces M n (rows M n w) = traces M n (rows M n v)) :
    M.sub (rows M n w) (rows M n v) := by
  have l := support s p
  have k := support s q
  have sub := traceSupport r k l h.symm
  intro a ha
  by_contra bad
  have test (i : M.obj) (hi : M.mem i n) :
      ∃ z, M.mem z (supp M n w) ∧ ¬ (M.mem z a ↔ M.mem z (read M v i)) := by
    by_contra none
    apply bad; apply memRows.mpr; refine ⟨i,hi,M.ext _ _ fun z => ?_⟩
    by_cases hz : M.mem z (supp M n w)
    · exact by_contra fun d => none ⟨z,hz,d⟩
    exact iff_of_false (fun t => hz ((M.union_spec _ _).mpr ⟨a,ha,t⟩))
      (fun t => hz (sub _ (inSupp.mpr ⟨i,hi,t⟩)))
  obtain ⟨t,ht,ht'⟩ := chooseFinite (p:=fun i z => ¬ (M.mem z a ↔ M.mem z (read M v i)))
    (by intros; qo) s test
  obtain ⟨_,b,hb,j⟩ := hitTrace r l k h ht ha
  obtain ⟨i,hi,rfl⟩ := memRows.mp hb
  apply ht' i hi
  have at_i (b : M.obj) : M.mem i (signs M n t b) ↔ M.mem (read M t i) b :=
    signsAt.trans (and_iff_right hi)
  rw [← at_i,j,at_i]

end Fiber323
