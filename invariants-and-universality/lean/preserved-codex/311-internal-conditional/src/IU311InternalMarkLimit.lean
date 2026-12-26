import IU311InternalMarkSchedule

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 7600

def scheduleDomain (M : Model.{u}) (d h n t' layout E G : M.obj) (j : N M) :=
  markDomain M d h (schedule M d h n t' layout E G j)
def scheduleGraph (M : Model.{u}) (d h n t' layout E G : M.obj) (j : N M) :=
  markGraph M d h E (schedule M d h n t' layout E G j)

variable {d h n t' layout E G : M.obj}

theorem vScheduleDomain {Γ : Type u} {A : Ctx M Γ} {j : Γ → N M} (hj : Num A j) :
    V A (fun t => scheduleDomain M d h n t' layout E G (j t)) :=
  vMarkDomain (schedule_num hj)
theorem vScheduleGraph {Γ : Type u} {A : Ctx M Γ} {j : Γ → N M} (hj : Num A j) :
    V A (fun t => scheduleGraph M d h n t' layout E G (j t)) :=
  vMarkGraph (schedule_num hj)

structure ScheduleCorrect (M : Model.{u}) (d h n t' layout E G : M.obj) : Prop where
  marked : ∀ j : N M, ColoredMark M d n t' layout
    (scheduleDomain M d h n t' layout E G j) (scheduleGraph M d h n t' layout E G j)
  grows : ∀ j : N M, M.sub (scheduleGraph M d h n t' layout E G j) (scheduleGraph M d h n t' layout E G (S j))
  coverage : ∀ j : N M, StageCoverage M d h n t' E G j
    (scheduleDomain M d h n t' layout E G (S j)) (scheduleGraph M d h n t' layout E G (S j))

theorem schedule_correct {t P K : M.obj} (raw : Raw M P K) (ht : Vector M n t)
    (occ : Occupied M n t d layout) (rich : Rich M d layout)
    (covers : ∀ c, Shape M n t c → c ≠ M.empty → ∃ i, M.mem i d ∧ read M layout i = c)
    (good : RawGoodSections M d G P) (fi : Injects M d h)
    (fn' : ∀ i, M.mem i d → M.mem (read M h i) M.omega)
    (enum : ∀ v, Seen M n (act M (build M (rawBank M P)) n t) v → ∃ k : N M, read M E k.v = v) :
    ScheduleCorrect M d h n (act M (build M (rawBank M P)) n t) layout E G := by
  let T := act M (build M (rawBank M P)) n t
  let w := schedule M d h n T layout E G
  have w0 : w 0 = cp 0 0 := iter_zero _ scheduleStep_def
  have wS (j : N M) : w (S j) = scheduleStep M d h n T layout E G j (w j) :=
    iter_succ _ scheduleStep_def _
  have δ : D (base M) (fun i => ColoredMark M d n T layout
      (markDomain M d h (w (asN M i))) (markGraph M d h E (w (asN M i)))) :=
    dColoredMark (V.const d) (V.const n) (V.const T) (V.const layout)
      (vMarkDomain (schedule_num (Num.norm (V.root M)))) (vMarkGraph (schedule_num (Num.norm (V.root M))))
  have helper (j : N M) (hmark : ColoredMark M d n T layout (markDomain M d h (w j))
      (markGraph M d h E (w j))) :
      ScheduleEdge M d h n T layout E G j (w j) (w (S j)) := by
    rw [wS]
    exact actual_step_admits raw ht occ rich covers good fi fn' enum j (w j) hmark
  have mark (j : N M) : ColoredMark M d n T layout (markDomain M d h (w j))
      (markGraph M d h E (w j)) := by
    apply D.ind (r:=fun j => ColoredMark M d n T layout (markDomain M d h (w j))
      (markGraph M d h E (w j))) δ _ _ j
    · rw [w0,zero_domain,zero_graph]
      exact empty_colored _ _ _ _
    · exact fun j mark => (helper j mark).1
  exact ⟨mark,fun j => (helper j (mark j)).2.2.1,fun j => (helper j (mark j)).2.2.2⟩

theorem schedule_mono (ok : ScheduleCorrect M d h n t' layout E G) {i j : N M} (ij : i ≤ j) :
    M.sub (scheduleGraph M d h n t' layout E G i) (scheduleGraph M d h n t' layout E G j) := by
  let Sg := scheduleGraph M d h n t' layout E G
  apply D.ind (r:=fun j => ∀ i : N M, i ≤ j → M.sub (Sg i) (Sg j)) _ _ _ j i ij
  · exact .allN (((Num.norm (V.last (base M))).le (Num.norm (V.root M)).up).imp
      (dSub (vScheduleGraph (Num.norm (V.last (base M)))) (vScheduleGraph (Num.norm (V.root M)).up)))
  · intro i e
    rw [anti e (zle _)]
    exact fun _ h => h
  · intro j ih i e
    rcases e with eq|lt
    · rw [eq]
      exact fun _ h => h
    · obtain eq|lt := ltS.mp lt
      · rw [eq]
        exact ok.grows j
      · exact fun _ h => ok.grows j _ (ih i (.inr lt) _ h)

def scheduleUnion (M : Model.{u}) (d h n t' layout E G : M.obj) :=
  cut M (PairBound M d (Cantor M)) fun e =>
    ∃ j : N M, M.mem e (scheduleGraph M d h n t' layout E G j)

theorem mem_scheduleUnion (ok : ScheduleCorrect M d h n t' layout E G) (x : M.obj) :
    M.mem x (scheduleUnion M d h n t' layout E G) ↔
      ∃ j : N M, M.mem x (scheduleGraph M d h n t' layout E G j) := by
  unfold scheduleUnion
  rw [mem_cut _ (.exN ((V.root M).up.mem (vScheduleGraph (Num.norm (V.last (base M))))))]
  refine ⟨And.right,fun ⟨j,h⟩ => ⟨?_,j,h⟩⟩
  obtain ⟨i,hs,rfl⟩ := ((ok.marked j).array.1 _).mp h
  exact pair_mem ((ok.marked j).slots _ hs) ((ok.marked j).array.2 _ hs)

theorem stage_pairs_cotimed (ok : ScheduleCorrect M d h n t' layout E G) {a b : M.obj}
    (ha : M.mem a (scheduleUnion M d h n t' layout E G))
    (hb : M.mem b (scheduleUnion M d h n t' layout E G)) :
    ∃ j : N M, M.mem a (scheduleGraph M d h n t' layout E G j) ∧
      M.mem b (scheduleGraph M d h n t' layout E G j) := by
  obtain ⟨i,hi⟩ := (mem_scheduleUnion ok _).mp ha
  obtain ⟨j,hj⟩ := (mem_scheduleUnion ok _).mp hb
  rcases split_lt i j with e|e
  · exact ⟨j,schedule_mono ok (le_of_lt e) _ hi,hj⟩
  · exact ⟨i,hi,schedule_mono ok e _ hj⟩

theorem read_scheduleUnion (ok : ScheduleCorrect M d h n t' layout E G) {i v : M.obj}
    (hit : M.atPair (scheduleUnion M d h n t' layout E G) i v) :
    read M (scheduleUnion M d h n t' layout E G) i = v := by
  apply pick_spec hit
  intro w hw
  obtain ⟨j,ha,hb⟩ := stage_pairs_cotimed ok hw hit
  exact (read_on (ok.marked j).array.1 ha).symm.trans (read_on (ok.marked j).array.1 hb)

structure RealizesBoard (M : Model.{u}) (d n t' layout G x : M.obj) : Prop where
  array : ArrayOn M d x
  injective : Injects M d x
  color : ∀ i, M.mem i d → Col M n t' (read M x i) (read M layout i)
  range : ∀ v, M.mem v (Values M x) ↔ Seen M n t' v
  tests : Pass M G x

theorem limit_realizes (ok : ScheduleCorrect M d h n t' layout E G)
    (fn' : ∀ i, M.mem i d → M.mem (read M h i) M.omega)
    (occupied : ∀ i, M.mem i d → read M layout i ≠ M.empty)
    (enum : ∀ v, Seen M n t' v → ∃ k : N M, read M E k.v = v) :
    RealizesBoard M d n t' layout G (scheduleUnion M d h n t' layout E G) := by
  let f := scheduleUnion M d h n t' layout E G
  let A := scheduleDomain M d h n t' layout E G
  let Z := scheduleGraph M d h n t' layout E G
  have contains (j : N M) : M.sub (Z j) f := fun _ hj => (mem_scheduleUnion ok _).mpr ⟨j,hj⟩
  have assigned (i : M.obj) (hi : M.mem i d) : ∃ j, M.mem i (A j) := by
    let j : N M := ⟨read M h i,fn' _ hi⟩
    exact ⟨S j,(ok.coverage j).1 i hi rfl⟩
  have pair_i (i : M.obj) (hi : M.mem i d) : ∃ j, M.mem i (A j) ∧
      M.atPair f i (read M (Z j) i) := by
    obtain ⟨j,h⟩ := assigned i hi
    exact ⟨j,h,contains j _ (((ok.marked j).array.1 _).mpr ⟨_,h,rfl⟩)⟩
  have on : On M d f := by
    intro z
    refine ⟨?_,?_⟩
    · intro hz
      obtain ⟨j,hj⟩ := (mem_scheduleUnion ok _).mp hz
      obtain ⟨i,hi,rfl⟩ := ((ok.marked j).array.1 _).mp hj
      exact ⟨i,(ok.marked j).slots _ hi,by rw [read_scheduleUnion ok hz]⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨j,_,hh⟩ := pair_i i hi
      rwa [read_scheduleUnion ok hh]
  have val (i : M.obj) (hi : M.mem i d) : M.mem (read M f i) (Cantor M) := by
    obtain ⟨j,h,hh⟩ := pair_i i hi
    rw [read_scheduleUnion ok hh]
    exact (ok.marked j).array.2 _ h
  refine ⟨⟨on,val⟩,?_,?_,?_,fun j => (ok.coverage j).2.2 _ ⟨⟨on,val⟩,contains (S j)⟩⟩
  · intro i k hi hk eq
    have p : M.atPair f i (read M f i) := (on _).mpr ⟨i,hi,rfl⟩
    have q : M.atPair f k (read M f k) := (on _).mpr ⟨k,hk,rfl⟩
    obtain ⟨j,px,qx⟩ := stage_pairs_cotimed ok p q
    obtain ⟨i',h_i,ei⟩ := ((ok.marked j).array.1 _).mp px
    obtain ⟨k',h_k,ek⟩ := ((ok.marked j).array.1 _).mp qx
    obtain ⟨rfl,r_i⟩ := op_inj ei
    obtain ⟨rfl,r_k⟩ := op_inj ek
    exact (ok.marked j).injective _ _ h_i h_k (r_i.symm.trans (eq.trans r_k))
  · intro i hi
    obtain ⟨j,h,p⟩ := pair_i i hi
    rw [read_scheduleUnion ok p]
    exact (ok.marked j).color _ h
  · intro v
    refine ⟨?_,?_⟩
    · intro hv
      obtain ⟨_,i,iv⟩ := (mem_values _ _).mp hv
      obtain ⟨j,hj⟩ := (mem_scheduleUnion ok _).mp iv
      obtain ⟨k,h,r⟩ := ((ok.marked j).array.1 _).mp hj
      obtain ⟨rfl,rfl⟩ := op_inj r
      exact seen_of_color (occupied _ ((ok.marked j).slots _ h)) ((ok.marked j).color _ h)
    · intro hv
      obtain ⟨j,ej⟩ := enum v hv
      have hx := (ok.coverage j).2.1 (ej.symm ▸ hv)
      rw [ej] at hx
      exact subset_values (contains (S j)) v hx

/-- Alternating the assigned slot, required actual value, and one open
test at every internal natural stage realizes the original generic
assertions on a single graph, without external countable choice. -/
theorem actual_realizing_board {t P K : M.obj} (raw : Raw M P K) (ht : Vector M n t)
    (occ : Occupied M n t d layout) (rich : Rich M d layout)
    (covers : ∀ c, Shape M n t c → c ≠ M.empty → ∃ i, M.mem i d ∧ read M layout i = c)
    (good : RawGoodSections M d G P) (fi : Injects M d h)
    (fn' : ∀ i, M.mem i d → M.mem (read M h i) M.omega)
    (enum : ∀ v, Seen M n (act M (build M (rawBank M P)) n t) v → ∃ k : N M, read M E k.v = v) :
    ∃ x, RealizesBoard M d n (act M (build M (rawBank M P)) n t) layout G x :=
  ⟨_,limit_realizes (schedule_correct raw ht occ rich covers good fi fn' enum) fn'
    (fun i hi => (occ i hi).2) enum⟩

end IU311Internal

#print axioms IU311Internal.schedule_correct
#print axioms IU311Internal.actual_realizing_board
