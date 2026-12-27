import IU881NextVector
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}

def historyEvent (a : N M) (E : M.obj) := marked M a (obsPull M d.G d.B E)

theorem history_borel (a : N M) (u : M.mem E (ActualBorel M)) :
    M.mem (historyEvent d a E) (ActualBorel M) := marked_borel a (pull_borel d.e u)

theorem history_mem (a : N M) (E : M.obj) (x : Real M) :
    M.mem x.v (historyEvent d a E) ↔ InCyl x a ∧ M.mem (observes d x).v E := by
  have t : M.mem x.v (IU882.C M) := (M.power_spec _ _).mpr x.sub
  rw [historyEvent,marked,tapeMeet_spec,inputCell_spec,pull_mem,view_eq,and_iff_right t,and_iff_right t]
  rfl

theorem child_event (h : Level n a) (k : b = 0 ∨ b = 1) (E : M.obj) (x : Real M) :
    M.mem x.v (historyEvent d (extend a b) E) ↔ M.mem x.v (historyEvent d a E) ∧ b = bit x n := by
  rw [history_mem,history_mem,next_word h x k]
  exact and_right_comm

def realised (n b : N M) (x : Real M) := nextCut d (Cyl x n) b (observes d x)

theorem realised_on (h : Level n a) (b : N M) (z : M.mem x.v (inputCell M a)) :
    realised d n b x = nextCut d a b (observes d x) := by
  rw [inputCell_spec,view_eq,canonical_word h] at z
  rw [realised,z.2]

def railName (a b : N M) (q : QPos M) := tapeSet M (fun y => cutHas (nextCut d a b y) q)

theorem railNameV (v : Num A i) (u : Num A j) (z : V A f) :
    V A (fun t => railName d (i t) (j t) (qRead M (f t))) :=
  vcut (V.const _) ((qReadV z).up.mem (nextV d v.up u.up (RV.view (V.last _))))

theorem realised_rails (n b : N M) : CutRails M (realised d n b) := by
  refine ⟨fun v => nextV d (cylD v (Num.const _)) (Num.const _) (observationV _ _ v),
    fun x => (next_rails d _ _).cut _,fun q => ?_⟩
  let J := fun i : N M => fun x : Real M => Level n i ∧ M.mem x.v (historyEvent d i (railName d i b q))
  have z : tapeSequence M J := by
    intro Γ A i y v u
    have r := railNameV d v (Num.const b) (V.const (qCode q))
    simp only [qRead_code] at r
    exact (levelD (Num.const _) v).and (u.v.mem
      (vTapeMeet (inputCellV v) (obsPullV _ _ r)))
  have t (i) : BTest M (J i) :=
    (test_const M _).conj (test_mem (history_borel d i ((next_rails d i b).test q)))
  apply BTest.borel
  apply (test_ex z t).of_iff
  intro x
  constructor
  · rintro ⟨i,h,v⟩
    rw [history_mem,canonical_word h] at v
    rw [realised,← v.1]
    exact (tapeSet_real ((next_rails d i b).has q).code _).mp v.2
  intro a
  exact ⟨Cyl x n,⟨x,rfl⟩,(history_mem d _ _ _).mpr ⟨own _ _,
    (tapeSet_real ((next_rails d _ b).has q).code _).mpr a⟩⟩

/-- On names the first index is an arbitrary word, on inputs it is the
length of the actual prefix. The second index reads the proposed bit. -/
def bitEntry (raw : Bool) (x : Real M) (n b : N M) :=
  if raw then realised d n b x else nextCut d n b x

def bitBook (raw : Bool) (x : Real M) :=
  wordGraph M (fun n => wordGraph M (bitEntry d raw x n))

def bitGraph (raw : Bool) :=
  graphOn M (IU882.C M) (fun t => bitBook d raw (view M t))

theorem bitEntryV (raw : Bool) (v : RV A y) (h : Num A i) (k : Num A j) :
    V A (fun t => bitEntry d raw (y t) (i t) (j t)) := by
  cases raw
  · exact nextV d h k v
  exact nextV d (cylD v h) k (observationV _ _ v)

theorem bitRowV (raw : Bool) (v : RV A y) (h : Num A i) :
    V A (fun t => wordGraph M (bitEntry d raw (y t) (i t))) :=
  vgraph (V.const _) (bitEntryV d raw v.up h.up (Num.norm (V.last _)))

theorem bitBookV (raw : Bool) (v : RV A y) :
    V A (fun t => bitBook d raw (y t)) :=
  vgraph (V.const _) (bitRowV d raw v.up (Num.norm (V.last _)))

theorem bit_row (raw : Bool) (x : Real M) (n : N M) :
    wordTable M (NumberCuts M) (bitEntry d raw x n) := by
  apply word_table (bitEntryV d raw (RV.const x) (Num.const n) (Num.norm (V.root M)))
  intro b
  cases raw
  · exact (next_rails d n b).cut x
  exact (realised_rails d n b).cut x

theorem bit_book (raw : Bool) (x : Real M) :
    wordTable M (wordRows M (NumberCuts M)) (fun n => wordGraph M (bitEntry d raw x n)) :=
  word_table (bitRowV d raw (RV.const x) (Num.norm (V.root M))) (fun n => row_in (bit_row d raw x n).1)

theorem bit_graph (raw : Bool) :
    Maps M (IU882.C M) (wordRows M (wordRows M (NumberCuts M))) (bitGraph d raw) ∧
    ∀ (x : Real M) (n b : N M),
      read M (read M (read M (bitGraph d raw) x.v) n.v) b.v = bitEntry d raw x n b := by
  have v := bitBookV d raw (RV.view (V.root M))
  refine ⟨maps_graph v (fun _ _ => row_in (bit_book d raw _).1),fun x n b => ?_⟩
  have k : M.mem x.v (IU882.C M) := (M.power_spec _ _).mpr x.sub
  rw [bitGraph,rd_graph v k,view_eq,bitBook,(bit_book d raw x).2,(bit_row d raw x n).2]

end IU881.Freeze
