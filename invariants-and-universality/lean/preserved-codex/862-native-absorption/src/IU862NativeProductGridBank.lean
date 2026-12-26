import IU862NativeProjectiveCylinders
import J821Levels

/-! Exact bridge from a clopen square grid to finitely many
disjoint weighted cylinders on the model's actual tape. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5500

def GridDepth (k : N M) := S (cp k k)

theorem numGridDepth {Γ : Type u} {A : Ctx M Γ} {k : Γ → N M}
    (dk : Num A k) : Num A (fun t => GridDepth (k t)) := (dk.cp dk).s

def GridLabels (M : Model.{u}) (E : M.obj) (k : N M) :=
  collect M fun w => ∃ r, M.mem r E ∧
    w = (IU821FO.Cyl (Flatten M r) (GridDepth k)).v

variable {Γ : Type u} {A : Ctx M Γ}

theorem vGridLabel {r : Γ → M.obj} {k : Γ → N M} (dr : V A r) (dk : Num A k) :
    V A (fun t => (IU821FO.Cyl (Flatten M (r t)) (GridDepth (k t))).v) :=
  (IU821FO.cylD (vFlatten dr) (numGridDepth dk)).v

theorem gridLabels_spec (E : M.obj) (k : N M) (w : M.obj) :
    M.mem w (GridLabels M E k) ↔ ∃ r, M.mem r E ∧
      w = (IU821FO.Cyl (Flatten M r) (GridDepth k)).v :=
  collect_spec _ (replace E (vGridLabel (V.root M) (Num.const k))) _

theorem vGridLabels {E : Γ → M.obj} {k : Γ → N M} (dE : V A E) (dk : Num A k) :
    V A (fun t => GridLabels M (E t) (k t)) := by
  apply V.spec (r:=fun t Q => ∀ w, M.mem w Q ↔
    ∃ r, M.mem r (E t) ∧ w = (IU821FO.Cyl (Flatten M r) (GridDepth (k t))).v)
  · apply D.all
    apply D.iff ((V.last _).mem (V.last A).up)
    apply D.ex
    exact ((V.last _).mem dE.up.up.up).and
      ((V.last A.up).up.eq (vGridLabel (V.last _) dk.up.up.up))
  · exact fun t Q => ⟨fun h => M.ext _ _ fun z => (h z).trans (gridLabels_spec _ _ z).symm,
      by rintro rfl; exact gridLabels_spec _ _⟩

theorem gridLabel_level {E : M.obj} {k w : N M} (h : M.mem w.v (GridLabels M E k)) :
    IU821FO.Level (GridDepth k) w := by
  obtain ⟨r,_,e⟩ := (gridLabels_spec E k w.v).mp h
  exact ⟨Flatten M r,N.ext e⟩

theorem gridLabel_finite (E : M.obj) (k : N M) :
    ∃ n : N M, IU821FO.Card (fun w : N M => M.mem w.v (GridLabels M E k)) n := by
  obtain ⟨b,h⟩ := (IU821FO.level_count (M:=M) (GridDepth k)).bounded
  exact ⟨_,IU821FO.counted (fun a => a.v.mem (V.const _))
    ⟨b,fun _ e => h _ (gridLabel_level e)⟩⟩

theorem grid_decided_label {E r : M.obj} {k : N M}
    (g : GridDecided M E k) (hr : M.mem r (RawSpace M M.omega)) :
    M.mem r E ↔ M.mem (IU821FO.Cyl (Flatten M r) (GridDepth k)).v (GridLabels M E k) := by
  constructor
  · intro h
    exact (gridLabels_spec _ _ _).mpr ⟨r,h,rfl⟩
  · intro h
    obtain ⟨s,e,eq⟩ := (gridLabels_spec _ _ _).mp h
    have agree : TapePrefix M (GridDepth k) (Flatten M r) (Flatten M s) := by
      have h1 := IU821FO.own (Flatten M r) (GridDepth k)
      have h2 := IU821FO.own (Flatten M s) (GridDepth k)
      have h2' : IU821FO.InCyl (Flatten M s) (IU821FO.Cyl (Flatten M r) (GridDepth k)) :=
        (N.ext eq).symm ▸ h2
      have ag := h1.same h2'
      rwa [IU821FO.Cyl,lo_tab] at ag
    exact (g.2 _ _ hr (g.1 _ e) (tape_prefix_controls_grid agree)).mpr e

def WordTape (w : N M) := tape (fun j => look w j)

theorem wordTape_in (w : N M) : IU821FO.InCyl (WordTape w) w := by
  have h : Inside (fun j => look w j) :=
    graph_exists ((Num.const w).look (Num.norm (V.root M)))
  exact fun j _ => h.bit_tape j

theorem rvWordTape {w : Γ → N M} (d : Num A w) :
    RV A (fun t => WordTape (w t)) := by
  apply FnV.tape
  unfold FnV
  exact d.up.look (Num.norm (V.last A))

theorem wordTape_label {n w : N M} (h : IU821FO.Level n w) :
    IU821FO.Cyl (WordTape w) n = w := by
  obtain ⟨x,rfl⟩ := h
  exact IU821FO.cyl_eq (fun i hi => (IU821FO.agreeCyl (wordTape_in (IU821FO.Cyl x n)) i hi).symm)

theorem member_grid_iff_in_word {E r : M.obj} {k : N M}
    (g : GridDecided M E k) (hr : M.mem r (RawSpace M M.omega)) :
    M.mem r E ↔ ∃ w : N M, M.mem w.v (GridLabels M E k) ∧ IU821FO.InCyl (Flatten M r) w := by
  rw [grid_decided_label g hr]
  constructor
  · intro h
    exact ⟨_,h,IU821FO.own _ _⟩
  · rintro ⟨w,hw,p⟩
    obtain ⟨x,rfl⟩ := gridLabel_level hw
    have e := IU821FO.cyl_eq (IU821FO.agreeCyl p)
    exact (congrArg N.v e ▸ hw)

theorem grid_words_disjoint {E : M.obj} {k u v : N M}
    (hu : M.mem u.v (GridLabels M E k)) (hv : M.mem v.v (GridLabels M E k))
    (h : u ≠ v) (x : Real M) : ¬ (IU821FO.InCyl x u ∧ IU821FO.InCyl x v) := by
  rintro ⟨a,b⟩
  obtain ⟨y,rfl⟩ := gridLabel_level hu
  obtain ⟨z,rfl⟩ := gridLabel_level hv
  exact h (IU821FO.cyl_eq (fun i hi => (IU821FO.agreeCyl a i hi).trans (IU821FO.agreeCyl b i hi).symm))

def GridWeights (M : Model.{u}) (g E : M.obj) (k : N M) :=
  InternalGraph M (GridLabels M E k) (fun w =>
    read M g (M.ordered (GridDepth k).v (WordTape (asN M w)).v))

theorem gridWeights_graph (g E : M.obj) (k : N M) :
    GraphOn M (GridLabels M E k) (GridWeights M g E k) (fun w =>
    read M g (M.ordered (GridDepth k).v (WordTape (asN M w)).v)) :=
  internal_graph_spec ((V.const g).rd ((V.const _).ord (rvWordTape (Num.norm (V.root M))).v))

theorem gridWeights_maps {T one add g E : M.obj} (p : ProjectiveCylinders M T one add g)
    (k : N M) : Maps M (GridLabels M E k) T (GridWeights M g E k) := by
  apply maps_of_graph (gridWeights_graph _ _ _)
  intro w _
  exact p.1.2 _ (pair_mem (GridDepth k).ok ((C_spec _).mpr ⟨_,rfl⟩))

theorem gridWeights_actual_factor {Borel T one add mul laws : M.obj}
    (op : ScalarProduct M T one add mul) (μ : RowCylinderMeasures M Borel T one add laws)
    {E : M.obj} {k : N M} {x : Real M} (h : M.mem (IU821FO.Cyl x (GridDepth k)).v (GridLabels M E k)) :
    read M (GridWeights M (CylinderWeightGraph M T one mul laws) E k)
      (IU821FO.Cyl x (GridDepth k)).v = PrefixWeight M T one mul laws (GridDepth k) x := by
  rw [at_read (gridWeights_graph _ _ _) h,asN_v,cylinderWeight_read]
  exact prefixWeight_eq op μ (fun i hi => (IU821FO.agreeCyl (wordTape_in _) i hi).symm)

/-- The same compact input from the section receiver is exactly the
intersection of the coded finite grid events just weighted. -/
theorem grid_word_compact_intersection {K O r : M.obj}
    (c : CodedClosedRows M K O) (sub : M.sub K (RawSpace M M.omega))
    (hr : M.mem r (RawSpace M M.omega)) :
    M.mem r K ↔ ∀ k : N M, M.mem (IU821FO.Cyl (Flatten M r) (GridDepth k)).v
      (GridLabels M (GridHull M K k) k) := by
  rw [gridHull_intersection c sub]
  exact forall_congr' fun k => grid_decided_label (gridHull_gridDecided K k) hr

def CompactLabelBank (M : Model.{u}) (K : M.obj) :=
  InternalGraph M M.omega (fun v => GridLabels M (GridHull M K (asN M v)) (asN M v))

theorem compactLabelBank_read (K : M.obj) (k : N M) :
    read M (CompactLabelBank M K) k.v = GridLabels M (GridHull M K k) k := by
  let n := Num.norm (V.root M)
  have h : GraphOn M M.omega (CompactLabelBank M K)
      (fun v => GridLabels M (GridHull M K (asN M v)) (asN M v)) :=
    internal_graph_spec (vGridLabels (vGridHull _ n) n)
  rw [at_read h k.ok,asN_v]

end IU862.Native.Iteration.Raw
end
