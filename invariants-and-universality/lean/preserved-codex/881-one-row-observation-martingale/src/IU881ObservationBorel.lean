import IU881Observation
import IU862NativeBorelFinite

/-! Internal Borel sets for the first-live observation. The union is the
union of a graph in M with domain M.omega, including nonstandard indices. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift IU821FO IU862.Native.Arithmetic IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {r : Γ → Real M}
         {G B : M.obj} {p : Real M} {P Q : Real M → Prop}

def tapeSet (M : Model.{u}) (P : Real M → Prop) :=
  cut M (IU882.C M) (fun t => P (view M t))

theorem tapeSet_mem (d : Region M P) (t : M.obj) :
    M.mem t (tapeSet M P) ↔ M.mem t (IU882.C M) ∧ P (view M t) :=
  mem_cut _ (d (RV.view (V.root M))) _

theorem tapeSet_real (d : Region M P) (x : Real M) :
    M.mem x.v (tapeSet M P) ↔ P x := by
  rw [tapeSet_mem d,view_eq,IU882.C,and_iff_right ((M.power_spec _ _).mpr x.sub)]

theorem closed_borel (d : Region M P) (h : Overt (fun x => ¬ P x)) :
    M.mem (tapeSet M P) (ActualBorel M) := by
  have dc : Region M (fun x => ¬ P x) := fun v => (d v).neg
  have u : ModelOpen M (tapeSet M (fun x => ¬ P x)) := by
    refine ⟨fun _ a => ((tapeSet_mem dc _).mp a).1,fun x a => ?_⟩
    obtain ⟨l,b⟩ := h x ((tapeSet_real dc _).mp a)
    exact ⟨l,fun y c => (tapeSet_real dc _).mpr (b _ c)⟩
  have r : tapeSet M P = ClopenDiff M (IU882.C M) (tapeSet M (fun x => ¬ P x)) := by
    apply M.ext
    intro t
    rw [tapeSet_mem d,clopenDiff_spec,tapeSet_mem dc]
    exact and_congr_right fun a => by rw [and_iff_right a,not_not]
  rw [r]
  exact (actualBorel_sigma M).2.2.1 _ (actualBorel_open u)

def tapeSequence (M : Model.{u}) (F : N M → Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {r : Γ → Real M},
    Num A i → RV A r → D A (fun t => F (i t) (r t))

variable {F : N M → Real M → Prop}

theorem tape_ex (d : tapeSequence M F) : Region M (fun x => ∃ i, F i x) := by
  intro Γ A r v
  exact D.exN (d (Num.norm (V.last A)) v.up)

def tapeRoster (M : Model.{u}) (F : N M → Real M → Prop) :=
  graphOn M M.omega (fun t => tapeSet M (F (asN M t)))

theorem tape_roster (d : tapeSequence M F)
    (s : ∀ i, M.mem (tapeSet M (F i)) (ActualBorel M)) :
    Maps M M.omega (ActualBorel M) (tapeRoster M F) ∧
    (∀ i : N M, read M (tapeRoster M F) i.v = tapeSet M (F i)) ∧
    tapeSet M (fun x => ∃ i, F i x) = RosterUnion M (tapeRoster M F) := by
  have v : V (base M) (fun t => tapeSet M (F (asN M t))) :=
    vcut (V.const _) (d (Num.norm (V.root M)).up (RV.view (V.last _)))
  have a (i : N M) : read M (tapeRoster M F) i.v = tapeSet M (F i) := by
    rw [tapeRoster,rd_graph v i.ok,asN_v]
  refine ⟨maps_graph v (fun _ _ => s _),a,?_⟩
  apply M.ext
  intro t
  rw [tapeSet_mem (tape_ex d),rosterUnion_spec]
  apply and_congr_right
  intro b
  exact exists_congr fun i => by
    rw [a,tapeSet_mem (P:=F i) (fun r => d (Num.const i) r),and_iff_right b]

theorem roster_borel (d : tapeSequence M F)
    (s : ∀ i, M.mem (tapeSet M (F i)) (ActualBorel M)) :
    M.mem (tapeSet M (fun x => ∃ i, F i x)) (ActualBorel M) := by
  obtain ⟨m,_,e⟩ := tape_roster d s
  rw [e]
  exact (actualBorel_sigma M).2.2.2 _ m

theorem live_borel (M : Model.{u}) (G B : M.obj) :
    M.mem (tapeSet M (fun x => ∃ i, live M G B i x)) (ActualBorel M) :=
  roster_borel (F:=live M G B) (fun a v => liveD' G B a v)
    (fun i => closed_borel (fun v => liveD' _ _ (Num.const _) v) (outside_open M G B i))

def earlier (M : Model.{u}) (G B : M.obj) (i : N M) (x : Real M) :=
  ∃ j, j < i ∧ live M G B j x

theorem earlierD (G B : M.obj) {i : Γ → N M} (a : Num A i) (v : RV A r) :
    D A (fun t => earlier M G B (i t) (r t)) := by
  have b := Num.norm (V.last A)
  exact D.exN ((b.lt a.up).and (liveD' G B b v.up))

theorem earlier_borel (M : Model.{u}) (G B : M.obj) (i : N M) :
    M.mem (tapeSet M (earlier M G B i)) (ActualBorel M) := by
  apply roster_borel (F:=fun j x => j < i ∧ live M G B j x)
    (fun a v => (a.lt (Num.const i)).and (liveD' G B a v))
  intro j
  apply closed_borel (fun v => ((Num.const j).lt (Num.const i)).and (liveD' G B (Num.const j) v))
  intro x t
  by_cases a : j < i
  · obtain ⟨l,c⟩ := outside_open M G B j x (fun b => t ⟨a,b⟩)
    exact ⟨l,fun y b h => c _ b h.2⟩
  exact ⟨0,fun _ _ h => a h.1⟩

def onFirst (M : Model.{u}) (G B : M.obj) (w i : N M) (x : Real M) :=
  onPiece M G B w i x ∧ ¬ earlier M G B i x

theorem onFirst_seq (M : Model.{u}) (G B : M.obj) (w : N M) :
    tapeSequence M (onFirst M G B w) :=
  fun a v => (onPieceD G B (Num.const w) a v).and (earlierD G B a v).neg

theorem onFirst_borel (e : obstructs p G B) (w i : N M) :
    M.mem (tapeSet M (onFirst M G B w i)) (ActualBorel M) := by
  have a : Region M (onPiece M G B w i) := fun v => onPieceD _ _ (Num.const _) (Num.const _) v
  have b : Region M (earlier M G B i) := fun v => earlierD _ _ (Num.const _) v
  have t : tapeSet M (onFirst M G B w i) =
      ClopenDiff M (tapeSet M (onPiece M G B w i)) (tapeSet M (earlier M G B i)) := by
    apply M.ext
    intro z
    rw [tapeSet_mem (P:=onFirst M G B w i) (fun v => onFirst_seq M G B w (Num.const _) v),
      clopenDiff_spec,tapeSet_mem a,tapeSet_mem b]
    exact ⟨fun ⟨h,u,v⟩ => ⟨⟨h,u⟩,fun y => v y.2⟩,fun ⟨⟨h,u⟩,v⟩ => ⟨h,u,fun y => v ⟨h,y⟩⟩⟩
  rw [t]
  exact borel_diff_two (closed_borel a (onPiece_closed e w i)) (earlier_borel M G B i)

def observationCell (M : Model.{u}) (G B : M.obj) (w : N M) :=
  tapeSet M (fun x => InCyl (observation M G B x) w)

theorem observationCellV (G B : M.obj) {i : Γ → N M} (a : Num A i) :
    V A (fun t => observationCell M G B (i t)) :=
  vcut (V.const _) (inCylD (observationV G B (RV.view (V.last A))) a.up)

theorem observationCell_mem (G B : M.obj) (w : N M) (z : M.obj) :
    M.mem z (observationCell M G B w) ↔
      M.mem z (IU882.C M) ∧ InCyl (observation M G B (view M z)) w :=
  tapeSet_mem (P:=fun x => InCyl (observation M G B x) w)
    (fun v => inCylD (observationV G B v) (Num.const _)) _

theorem observationCell_borel (e : obstructs p G B) (w : N M) :
    M.mem (observationCell M G B w) (ActualBorel M) := by
  let U := tapeSet M (fun x => ∃ i, onFirst M G B w i x)
  let E := tapeSet M (fun x => ∃ i, live M G B i x)
  have u : M.mem U (ActualBorel M) := roster_borel (onFirst_seq M G B w) (onFirst_borel e w)
  have d : Region M (fun x => ∃ i, onFirst M G B w i x) := tape_ex (onFirst_seq M G B w)
  have h : Region M (fun x => ∃ i, live M G B i x) := tape_ex (F:=live M G B) (fun a v => liveD' G B a v)
  by_cases b : InCyl (zeroTape M) w
  · have r : observationCell M G B w = TapeUnion M U (ClopenDiff M (IU882.C M) E) := by
      apply M.ext
      intro z
      unfold U E
      rw [observationCell_mem,observation_word,tapeUnion_spec,tapeSet_mem d,
        clopenDiff_spec,tapeSet_mem h,and_iff_right b]
      exact ⟨fun ⟨a,t⟩ => t.elim (fun y => .inl ⟨a,y⟩) (fun y => .inr ⟨a,fun l => y l.2⟩),
        fun t => t.elim (fun y => ⟨y.1,.inl y.2⟩) (fun y => ⟨y.1,.inr (fun l => y.2 ⟨y.1,l⟩)⟩)⟩
    rw [r]
    exact borel_union_two u ((actualBorel_sigma M).2.2.1 _ (live_borel M G B))
  have r : observationCell M G B w = U := by
    apply M.ext
    intro z
    unfold U
    rw [observationCell_mem,observation_word,tapeSet_mem d]
    exact and_congr_right fun _ => ⟨fun t => t.resolve_right (fun y => b y.1),Or.inl⟩
  rwa [r]

end IU881.Freeze
