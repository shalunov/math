import IU862NativeRepresentedRowImage

/-! The actual closed high-section limit for a positive compact
section. The finite weighted estimate and the descending-limit
passage are explicitly separate. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 7300000
set_option maxRecDepth 7800

variable {Γ : Type u} {C : Ctx M Γ}
local infixl:70 " *ₘ " => times

theorem read_off_graph {X g : M.obj} {F : M.obj → M.obj}
    (hf : GraphOn M X g F) {i : M.obj} (out : ¬ M.mem i X) : read M g i = M.empty := by
  unfold IU823FO.read IU823FO.pick
  split
  · rename_i h
    obtain ⟨y,h,_⟩ := h
    change M.mem (M.ordered i y) g at h
    obtain ⟨j,a,e⟩ := (hf _).mp h
    exact (out ((op_inj e).1.symm ▸ a)).elim
  · rfl

theorem append_raw_mem {p : M.obj} {n : N M} (hp : M.mem p (RawSpace M n.v)) (x : Real M) :
    M.mem (Append M n p x.v) (RawSpace M (S n).v) := by
  apply (rawSpace_spec _ _).mpr
  apply maps_of_graph (append_graph _ _ _)
  intro i h
  rcases (succ_mem_iff _ _).mp h with rfl|v
  · simp only [AppValue,ite_true]
    exact (C_spec _).mpr ⟨x,rfl⟩
  · have ne : i ≠ n.v := fun s => ir n (show M.mem n.v n.v from s ▸ v)
    rw [AppValue,ite_eq_right ne]
    exact ((rawSpace_spec _ _).mp hp).2 _ v

theorem append_grid_of_bits {p : M.obj} {n k : N M} {x y : Real M}
    (pre : TapePrefix M k x y) :
    GridAgree M k (Append M n p x.v) (Append M n p y.v) := by
  intro i j _ hj
  by_cases hi : i < S n
  · rw [at_read (append_graph n p x.v) hi,at_read (append_graph n p y.v) hi]
    rcases ltS.mp hi with rfl | h
    · simp only [AppValue,ite_true,view_eq]
      exact pre j hj
    · rw [AppValue,AppValue,ite_eq_right (fun e => ne_of_lt h (N.ext e)),
        ite_eq_right (fun e => ne_of_lt h (N.ext e))]
  · rw [read_off_graph (append_graph n p x.v) hi,read_off_graph (append_graph n p y.v) hi]

def CellSection (M : Model.{u}) (K p : M.obj) (n k : N M) (x : Real M) :=
  Section M (S n) (Append M n p x.v) (GridHull M (RowsOfTapeEvent M K) k)

def CellMass (M : Model.{u}) (laws K p : M.obj) (n k : N M) (x : Real M) :=
  read M (read M (TailMeasureBank M laws) (S n).v) (CellSection M K p n k x)

theorem vCellMass (laws K p : M.obj) (n : N M) {k : Γ → N M} {x : Γ → Real M}
    (dk : Num C k) (dx : RV C x) :
    V C (fun t => CellMass M laws K p n (k t) (x t)) :=
  (V.const (read M (TailMeasureBank M laws) (S n).v)).rd
    (vSection (Num.const (S n)) (vAppend (Num.const n) (V.const p) dx.v) (vGridHull _ dk))

theorem cellMass_local {laws K p : M.obj} {n k : N M} {x y : Real M}
    (hp : M.mem p (RawSpace M n.v)) (pre : TapePrefix M k x y) :
    CellMass M laws K p n k x = CellMass M laws K p n k y := by
  unfold CellMass CellSection
  rw [section_same_prefix_grid (gridHull_gridDecided _ _) (append_raw_mem hp x) (append_raw_mem hp y)
    (append_grid_of_bits pre)]
 
theorem cellMass_cut (laws K p : M.obj) (n k : N M) (x : Real M) :
    M.mem (CellMass M laws K p n k x) (NumberCuts M) := by
  unfold CellMass CellSection
  rw [tailMeasureBank_read laws (S n) (sections_raw_sub _ _ _)]
  exact outer_candidate_mem _ _

theorem cellMass_decreases {laws K p : M.obj} (n : N M) {i j : N M} (h : i ≤ j) (x : Real M) :
    M.sub (CellMass M laws K p n j x) (CellMass M laws K p n i x) := by
  simp only [CellMass,CellSection,tailMeasureBank_read laws (S n) (sections_raw_sub _ _ _)]
  apply outer_candidate_mono
  apply tapeImage_mono
  intro z e
  rw [section_spec] at e ⊢
  exact ⟨e.1,gridHull_decreasing _ h _ e.2⟩

def HighCells (M : Model.{u}) (laws K p : M.obj) (n k : N M) (q : QPos M) :=
  collect M (fun x => M.mem x (IU882.C M) ∧ cutHas (CellMass M laws K p n k (view M x)) q)

theorem highCells_spec (laws K p : M.obj) (n k : N M) (q : QPos M) (x : M.obj) :
    M.mem x (HighCells M laws K p n k q) ↔
      M.mem x (IU882.C M) ∧ cutHas (CellMass M laws K p n k (view M x)) q :=
  collect_spec _ (sep _ ((V.const (qCode q)).mem
    (vCellMass laws K p n (Num.const k) (RV.view (V.root M))))) _

theorem vHighCells (laws K p : M.obj) (n : N M) (q : QPos M) {k : Γ → N M} (dk : Num C k) :
    V C (fun t => HighCells M laws K p n (k t) q) := by
  apply V.spec (r:=fun t A => ∀ x, M.mem x A ↔ M.mem x (IU882.C M) ∧
    cutHas (CellMass M laws K p n (k t) (view M x)) q)
  · apply D.all
    let x := V.last C.up
    exact (x.mem (V.last C).up).iff ((x.mem (V.const _)).and
      ((V.const (qCode q)).mem (vCellMass laws K p n dk.up.up (RV.view x))))
  · exact fun t A => ⟨fun h => M.ext _ _ fun x => (h x).trans (highCells_spec _ _ _ _ _ _ x).symm,
      by rintro rfl; exact highCells_spec _ _ _ _ _ _⟩

theorem highCells_clopen {laws K p : M.obj} {n : N M} (hp : M.mem p (RawSpace M n.v))
    (q : QPos M) (k : N M) :
    InternallyClopen M (HighCells M laws K p n k q) := by
  refine ⟨fun x h => ((highCells_spec _ _ _ _ _ _ _).mp h).1,k,?_⟩
  intro x y pre
  simp only [highCells_spec,view_eq,cellMass_local hp pre]
  exact and_congr ⟨fun _ => (C_spec _).mpr ⟨_,rfl⟩,fun _ => (C_spec _).mpr ⟨_,rfl⟩⟩ Iff.rfl

def HighBank (M : Model.{u}) (laws K p : M.obj) (n : N M) (q : QPos M) :=
  InternalGraph M M.omega (fun k => HighCells M laws K p n (asN M k) q)

theorem highBank_graph (laws K p : M.obj) (n : N M) (q : QPos M) :
    GraphOn M M.omega (HighBank M laws K p n q) (fun k => HighCells M laws K p n (asN M k) q) :=
  internal_graph_spec (vHighCells laws K p n q (Num.norm (V.root M)))

theorem highBank_read (laws K p : M.obj) (n k : N M) (q : QPos M) :
    read M (HighBank M laws K p n q) k.v = HighCells M laws K p n k q := by
  rw [at_read (highBank_graph laws K p n q) k.ok,asN_v]

theorem highBank_maps {laws K p : M.obj} {n : N M} (hp : M.mem p (RawSpace M n.v)) (q : QPos M) :
    Maps M M.omega (ActualBorel M) (HighBank M laws K p n q) := by
  apply maps_of_graph (highBank_graph laws K p n q)
  intro k _
  obtain ⟨s,_,a⟩ := highCells_clopen hp (laws:=laws) (K:=K) q (asN M k)
  exact actualBorel_open ⟨s,tapeLocal_open a⟩

theorem highBank_decreases (laws K p : M.obj) (n : N M) (q : QPos M) :
    Decreasing M (HighBank M laws K p n q) := by
  intro i j h x e
  simp only [highBank_read,highCells_spec] at e ⊢
  exact ⟨e.1,cellMass_decreases n h _ _ e.2⟩

def HighLimit (M : Model.{u}) (laws K p : M.obj) (n : N M) (q : QPos M) :=
  ClopenDiff M (IU882.C M) (RosterUnion M (ComplementRoster M (HighBank M laws K p n q)))

theorem highLimit_spec (laws K p : M.obj) (n : N M) (q : QPos M) (x : M.obj) :
    M.mem x (HighLimit M laws K p n q) ↔
      ∀ k : N M, M.mem x (read M (HighBank M laws K p n q) k.v) := by
  simp only [HighLimit,clopenDiff_spec,rosterUnion_spec,complementRoster_read,highBank_read,highCells_spec]
  exact ⟨fun ⟨a,b⟩ n => ⟨a,Classical.byContradiction (fun h => b ⟨a,n,a,fun e => h e.2⟩)⟩,
    fun h => ⟨(h 0).1,fun ⟨_,n,_,k⟩ => k (h n)⟩⟩

theorem highLimit_borel {laws K p : M.obj} {n : N M} (hp : M.mem p (RawSpace M n.v)) (q : QPos M) :
    M.mem (HighLimit M laws K p n q) (ActualBorel M) :=
  (actualBorel_sigma M).2.2.1 _ ((actualBorel_sigma M).2.2.2 _
    (complementRoster_maps (highBank_maps hp q)))

theorem highLimit_positive {laws K p μ : M.obj} {n : N M} (hp : M.mem p (RawSpace M n.v))
    (m : BorelProbability M μ) (cancel : BoundedCutCancel M) (q δ : QPos M)
    (h : ∀ k : N M, cutHas (read M μ (HighCells M laws K p n k q)) δ) :
    PositiveCut M (read M μ (HighLimit M laws K p n q)) := by
  have t := probability_continuity_above m cancel (HighBank M laws K p n q) (HighLimit M laws K p n q)
    (highBank_maps hp q) (highLimit_borel hp q) (highBank_decreases laws K p n q) (highLimit_spec laws K p n q)
  have lower : M.sub (RationalCut M δ) (read M μ (HighLimit M laws K p n q)) := by
    apply t.2.2 _ (rationalCut_mem δ)
    intro k
    rw [values_read,highBank_read]
    have e := highBank_maps (laws:=laws) (K:=K) hp q
    have b := e.2 _ k.ok
    rw [highBank_read] at b
    exact rational_cut_below_positive (m.1.2 _ b) (h k)
  exact ⟨qCode (qHalf δ),lower _ ((rationalCut_has _ _).mpr (q_half_lt _))⟩

theorem highLimit_good_child {Borel laws K p : M.obj} {n : N M}
    (μ : CodedRowProbabilities M Borel laws) (ad : AD M) (cancel : BoundedCutCancel M)
    (hp : M.mem p (RawSpace M n.v)) (closed : ModelOpen M (ClopenDiff M (IU882.C M) K))
    (q : QPos M) (x : Real M) (h : M.mem x.v (HighLimit M laws K p n q)) :
    PositiveCut M (read M (read M (TailMeasureBank M laws) (S n).v)
      (Section M (S n) (Append M n p x.v) (RowsOfTapeEvent M K))) := by
  have I := tail_closedSection_is_inf μ ad cancel (append_raw_mem hp x) closed
  have low : M.sub (RationalCut M q)
      (read M (read M (TailMeasureBank M laws) (S n).v)
        (Section M (S n) (Append M n p x.v) (RowsOfTapeEvent M K))) := by
    apply I.2.2 _ (rationalCut_mem q)
    intro k
    have e := (highLimit_spec laws K p n q x.v).mp h k
    rw [highBank_read,highCells_spec,view_eq] at e
    have c := tapeSectionBank_clopen (append_raw_mem hp x) (RowsOfTapeEvent M K) k
    have b := actualBorel_open ⟨c.1,tapeLocal_open c.2.choose_spec⟩
    rw [values_read,actualMeasure_read _ b,tapeSectionBank_read]
    have t := rational_cut_below_positive (cellMass_cut laws K p n k x) e.2
    unfold CellMass CellSection at t
    rw [tailMeasureBank_read laws (S n) (sections_raw_sub _ _ _)] at t
    exact t
  exact ⟨qCode (qHalf q),low _ ((rationalCut_has _ _).mpr (q_half_lt _))⟩

end IU862.Native.Arithmetic
end
