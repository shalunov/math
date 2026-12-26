import IU862NativeDegreeClosure

/-! Actual tail product measures, uniformly coded by the original
internally countable row-law roster. All values stay on the same
model and are not chosen from a new ambient collection. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6600000
set_option maxRecDepth 7100

variable {Γ : Type u} {C : Ctx M Γ}

def ShiftLawBank (M : Model.{u}) (L : M.obj) (n : N M) :=
  InternalGraph M M.omega (fun i => read M L (plus n (asN M i)).v)

theorem shiftLawBank_graph (L : M.obj) (n : N M) :
    GraphOn M M.omega (ShiftLawBank M L n) (fun i => read M L (plus n (asN M i)).v) :=
  internal_graph_spec ((V.const L).rd ((Num.const n).add (Num.norm (V.root M))).v)

theorem shiftLawBank_read (L : M.obj) (n i : N M) :
    read M (ShiftLawBank M L n) i.v = read M L (plus n i).v := by
  rw [at_read (shiftLawBank_graph L n) i.ok,asN_v]

theorem vShiftLawBank (L : M.obj) {n : Γ → N M} (dn : Num C n) :
    V C (fun t => ShiftLawBank M L (n t)) := by
  apply V.spec (r:=fun t G => GraphOn M M.omega G (fun i => read M L (plus (n t) (asN M i)).v))
  · unfold GraphOn
    apply D.all
    apply D.iff ((V.last _).mem (V.last C).up)
    apply D.ex
    let i := V.last C.up.up
    exact (i.mem (V.const _)).and ((V.last C.up).up.eq
      (i.ord ((V.const L).rd (dn.up.up.up.add (Num.norm i)).v)))
  · exact fun t G => ⟨fun h => M.ext _ _ fun z => (h z).trans (shiftLawBank_graph _ _ z).symm,
      by rintro rfl; exact shiftLawBank_graph _ _⟩

theorem shiftLawBank_zero {T L : M.obj} (m : Maps M M.omega T L) : ShiftLawBank M L 0 = L := by
  apply graphOn_eq (shiftLawBank_graph L 0) m.1
  intro i hi
  let j : N M := ⟨i,hi⟩
  have e : plus 0 (asN M i) = j := by change plus 0 (asN M j.v) = j; rw [asN_v,comm,p0]
  rw [e]

theorem shifted_row_probabilities {Borel laws : M.obj} (μ : CodedRowProbabilities M Borel laws) (n : N M) :
    CodedRowProbabilities M Borel (ShiftLawBank M laws n) := by
  refine ⟨maps_of_graph (shiftLawBank_graph laws n) (fun _ _ => μ.row_maps.2 _ (plus n _).ok),
    μ.has_cyl,?_,?_⟩
  · intro i
    rw [shiftLawBank_read]
    exact μ.mass_one _
  · intro i E F G e f g p d
    simp only [shiftLawBank_read]
    exact μ.disjoint_add _ e f g p d

theorem vRowWeightsParam {laws : Γ → M.obj} {n : Γ → N M} {x : Γ → Real M}
    (dl : V C laws) (dn : Num C n) (dx : RV C x) :
    V C (fun t => RowWeights M (laws t) (n t) (x t)) := by
  apply V.spec (r:=fun t G => GraphOn M M.omega G
    (fun i => read M (read M (laws t) i) (RowEvent M (n t) (asN M i) (x t))))
  · unfold GraphOn
    apply D.all
    apply D.iff ((V.last _).mem (V.last C).up)
    apply D.ex
    let i := V.last C.up.up
    exact (i.mem (V.const _)).and ((V.last C.up).up.eq
      (i.ord ((dl.up.up.up.rd i).rd (vRowEvent dn.up.up.up (Num.norm i) dx.up.up.up))))
  · exact fun t G => ⟨fun h => M.ext _ _ fun z => (h z).trans (rowWeights_graph _ _ _ z).symm,
      by rintro rfl; exact rowWeights_graph _ _ _⟩

theorem vPrefixWeightParam (T one mul : M.obj) {laws : Γ → M.obj} {n : Γ → N M} {x : Γ → Real M}
    (dl : V C laws) (dn : Num C n) (dx : RV C x) :
    V C (fun t => PrefixWeight M T one mul (laws t) (n t) (x t)) :=
  vFoldProduct T one mul (vRowWeightsParam dl dn dx) dn

theorem vProductWeight {laws : Γ → M.obj} (dl : V C laws) :
    V C (fun t => ProductWeight M (laws t)) := by
  apply V.spec (r:=fun t G => GraphOn M (WeightDomain M) G (fun q =>
    PrefixWeight M (NumberCuts M) (CutOne M) (CutOperator M true) (laws t)
      (asN M (First M q)) (view M (Second M q))))
  · unfold GraphOn
    apply D.all
    apply D.iff ((V.last _).mem (V.last C).up)
    apply D.ex
    let i := V.last C.up.up
    exact (i.mem (V.const _)).and ((V.last C.up).up.eq
      (i.ord (vPrefixWeightParam _ _ _ dl.up.up.up
        (Num.norm (vFirst i)) (RV.view (vSecond i)))))
  · exact fun t G => ⟨fun h => M.ext _ _ fun z => (h z).trans (cylinderWeight_graph _ _ _ _ z).symm,
      by rintro rfl; exact cylinderWeight_graph _ _ _ _⟩

theorem vMarkedParam (zero : M.obj) {g E : Γ → M.obj} {n : Γ → N M}
    (dg : V C g) (dE : V C E) (dn : Num C n) :
    V C (fun t => MarkedWeights M zero (g t) (E t) (n t)) := by
  apply V.spec (r:=fun t F => GraphOn M (IU882.C M) F (MarkValue M zero (g t) (E t) (n t)))
  · unfold GraphOn
    apply D.all
    apply D.iff ((V.last _).mem (V.last C).up)
    apply D.ex
    let x := V.last C.up.up
    have v : V C.up.up.up (fun t => MarkValue M zero (g t.1.1.1) (E t.1.1.1) (n t.1.1.1) t.2) :=
      V.ite (x.mem dE.up.up.up) (dg.up.up.up.rd (dn.up.up.up.v.ord x)) (V.const _)
    exact (x.mem (V.const _)).and ((V.last C.up).up.eq (x.ord v))
  · exact fun t F => ⟨fun h => M.ext _ _ fun z => (h z).trans (marked_graph _ _ _ _ z).symm,
      by rintro rfl; exact marked_graph _ _ _ _⟩

theorem vClopenMassParam (T zero add : M.obj) {g E : Γ → M.obj} (dg : V C g) (dE : V C E) :
    V C (fun t => ClopenMass M T zero add (g t) (E t)) := by
  apply V.pick (r:=fun t B => ∃ n : N M, TapeLocal M (E t) n ∧
    B = ClopenValueAt M T zero add (g t) (E t) n) (V.const _)
  apply D.exN
  let n := Num.norm (V.last C.up)
  exact (dTapeLocal dE.up.up n).and ((V.last C).up.eq
    ((vReduce T add (vMarkedParam zero dg.up.up dE.up.up n) n).rd (V.const _)))

theorem vProductClopen {laws : Γ → M.obj} (dl : V C laws) :
    V C (fun t => ProductClopen M (laws t)) := by
  apply V.spec (r:=fun t G => GraphOn M (ClopenSpace M) G (ClopenMass M (NumberCuts M)
    M.empty (CutOperator M false) (ProductWeight M (laws t))))
  · unfold GraphOn
    apply D.all
    apply D.iff ((V.last _).mem (V.last C).up)
    apply D.ex
    let i := V.last C.up.up
    exact (i.mem (V.const _)).and ((V.last C.up).up.eq
      (i.ord (vClopenMassParam _ _ _ (vProductWeight dl.up.up.up) i)))
  · exact fun t G => ⟨fun h => M.ext _ _ fun z => (h z).trans (clopenLaw_graph _ _ _ _ z).symm,
      by rintro rfl; exact clopenLaw_graph _ _ _ _⟩

def RawTailLaw (M : Model.{u}) (laws : M.obj) (n : N M) :=
  InternalGraph M (M.power (RawSpace M M.omega)) (fun K =>
    OuterCandidate M (ProductClopen M (ShiftLawBank M laws n)) (TapeImage M K))

theorem rawTailLaw_graph (laws : M.obj) (n : N M) :
    GraphOn M (M.power (RawSpace M M.omega)) (RawTailLaw M laws n) (fun K =>
      OuterCandidate M (ProductClopen M (ShiftLawBank M laws n)) (TapeImage M K)) :=
  internal_graph_spec (vOuterCandidate (V.const _) (vTapeImage (V.root M)))

theorem vRawTailLaw (laws : M.obj) {n : Γ → N M} (dn : Num C n) :
    V C (fun t => RawTailLaw M laws (n t)) := by
  apply V.spec (r:=fun t G => GraphOn M (M.power (RawSpace M M.omega)) G
    (fun K => OuterCandidate M (ProductClopen M (ShiftLawBank M laws (n t))) (TapeImage M K)))
  · unfold GraphOn
    apply D.all
    apply D.iff ((V.last _).mem (V.last C).up)
    apply D.ex
    let K := V.last C.up.up
    exact (K.mem (V.const _)).and ((V.last C.up).up.eq
      (K.ord (vOuterCandidate (vProductClopen (vShiftLawBank laws dn.up.up.up))
        (vTapeImage K))))
  · exact fun t G => ⟨fun h => M.ext _ _ fun z => (h z).trans (rawTailLaw_graph _ _ z).symm,
      by rintro rfl; exact rawTailLaw_graph _ _⟩

def TailMeasureBank (M : Model.{u}) (laws : M.obj) :=
  InternalGraph M M.omega (fun n => RawTailLaw M laws (asN M n))

theorem tailMeasureBank_graph (laws : M.obj) :
    GraphOn M M.omega (TailMeasureBank M laws) (fun n => RawTailLaw M laws (asN M n)) :=
  internal_graph_spec (vRawTailLaw laws (Num.norm (V.root M)))

theorem tailMeasureBank_read (laws : M.obj) (n : N M) {K : M.obj}
    (k : M.sub K (RawSpace M M.omega)) :
    read M (read M (TailMeasureBank M laws) n.v) K =
      OuterCandidate M (ProductClopen M (ShiftLawBank M laws n)) (TapeImage M K) := by
  rw [at_read (tailMeasureBank_graph laws) n.ok,asN_v,
    at_read (rawTailLaw_graph laws n) ((M.power_spec _ _).mpr k)]

theorem tapeImage_rowsOfTapeEvent {K : M.obj} (k : M.sub K (IU882.C M)) :
    TapeImage M (RowsOfTapeEvent M K) = K := by
  apply M.ext
  intro x
  rw [tapeImage_spec,rowsOfTapeEvent_unflatten]
  constructor
  · rintro ⟨h,e⟩
    obtain ⟨r,rfl⟩ := (C_spec _).mp h
    rwa [view_eq] at e
  · intro e
    have h := k x e
    refine ⟨h,?_⟩
    obtain ⟨r,rfl⟩ := (C_spec _).mp h
    rwa [view_eq]

theorem tailMeasureBank_root {Borel laws K : M.obj} (μ : CodedRowProbabilities M Borel laws)
    (k : M.sub K (IU882.C M)) :
    read M (read M (TailMeasureBank M laws) (0 : N M).v) (RowsOfTapeEvent M K) =
      OuterCandidate M (ProductClopen M laws) K := by
  rw [tailMeasureBank_read laws 0 (rowsOfTapeEvent_sub K),shiftLawBank_zero μ.row_maps,tapeImage_rowsOfTapeEvent k]

theorem tailMeasureBank_empty {Borel laws : M.obj} (μ : CodedRowProbabilities M Borel laws) (n : N M) :
    read M (read M (TailMeasureBank M laws) n.v) M.empty = M.empty := by
  rw [tailMeasureBank_read laws n (fun x h => (M.empty_spec x h).elim)]
  have e : TapeImage M M.empty = M.empty := by
    apply M.ext
    intro z
    exact ⟨fun h => (M.empty_spec _ ((tapeImage_spec _ _).mp h).2).elim,
      fun h => (M.empty_spec _ h).elim⟩
  rw [e,outer_agrees_clopen (numeric_product_content (shifted_row_probabilities μ n)) (clopen_empty M),
    (numeric_product_content (shifted_row_probabilities μ n)).2.1]

end IU862.Native.Arithmetic
end
