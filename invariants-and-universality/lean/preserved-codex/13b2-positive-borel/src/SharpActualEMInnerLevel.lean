import SharpActualEMInnerReader
import SharpActualEMInnerRows
import SharpActualEMInnerHistory
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 35000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A B K U W a F : V.obj} {v : Nat → V.obj}

/-- Actual Def rows over the marked class with only inner maps. -/
theorem sharp_actual_em_inner_step (G : SharpEMGrammarAt V A v K)
    (vc : ∀ n, sharpLiteralConstructible V B (v n)) (kc : sharpLiteralConstructible V B K)
    (uc : sharpLiteralConstructible V B U) (wc : sharpLiteralConstructible V B W) :
    sharpEMReadStep V (sharpLiteralConstructible V B) v U W ↔ sharpMarkedDefBase V A U W := by
  let I := sharpLiteralConstructible V B
  have Z := sharp_actual_em_inner_zf V B
  rw [sharp_actual_em_base_cases Z.transitive v vc G.zero uc wc]
  refine or_congr Iff.rfl (and_congr_right fun ne => ?_)
  obtain ⟨J,h,ec,sc⟩ := sharp_actual_em_old_frame G vc kc uc ne
  have ok : ∀ k, I (sharpNewDefParameters J W k) := by
    rw [h.params]
    exact sharp_inner_env_push (sharp_inner_env_push vc uc) wc
  rw [← h.params W,sharp_fnew_def_on_actual_frame Z J h.root W ec sc ok h.full]
  have rows (Y : V.obj) (lit : sharpLiteralMarkedDef V A U Y) (X : V.obj) :
      V.mem X Y ↔ I X ∧ ∃ c g, V.mem c J.C ∧ V.mem g J.E ∧ sharpFrameDefines J c g X := by
    refine (sharp_actual_em_frame_rows J h.root h.codes h.seed lit X).trans
      ⟨fun r => ⟨?_,r⟩,And.right⟩
    obtain ⟨c,g,cc,ge,defn⟩ := r
    exact sharp_inner_row_member Z J uc ec sc (Z.transitive _ _ (ok 2) cc) ge defn
  refine ⟨fun h' => ?_,rows W⟩
  obtain ⟨Y,lit,_⟩ := sharp_literal_marked_def_exists_unique V A U
  have eq := V.laws.ext W Y fun x => (h' x).trans (rows Y lit x).symm
  exact eq.symm ▸ lit

theorem sharp_actual_em_inner_history (G : SharpEMGrammarAt V A v K)
    (vc : ∀ n, sharpLiteralConstructible V B (v n)) (kc : sharpLiteralConstructible V B K)
    (oa : V.Ordinal a) (fc : sharpLiteralConstructible V B F) :
    sharpClassSat V.mem (sharpLiteralConstructible V B) (push F (push a v)) sharpFNewHistory ↔
      relativeHistory V (sharpMarkedDefBase V A) a F := by
  have Z := sharp_actual_em_inner_zf V B
  let s := push F (push a v)
  apply sharp_history_absolute Z s (sharp_inner_env_push (sharp_inner_env_push vc (Z.ordinals _ oa)) fc) oa
  intro d W i z b y yc zc
  let t := push y (push b (push z (push i (push W (push d s)))))
  have slots : t ∘ sharpNewStepIndices 0 2 8 = push z (push y v) := by
    funext n
    rcases n with _|_|n <;> rfl
  unfold sharpFNewSuccAt
  refine (sharp_class_rename V.mem _ _ _ t).trans ?_
  rw [slots]
  exact sharp_actual_em_inner_step G vc kc yc zc

/-- An arbitrary marked parameter A present in L[B]. The successor
set is collected by replacement and separation inside L[B]. -/
theorem sharp_actual_em_inner_step_closed (G : SharpEMGrammarAt V A v K)
    (vc : ∀ n, sharpLiteralConstructible V B (v n)) (kc : sharpLiteralConstructible V B K)
    (uc : sharpLiteralConstructible V B U) (step : sharpMarkedDefBase V A U W) :
    sharpLiteralConstructible V B W := by
  have Z := sharp_actual_em_inner_zf V B
  rcases step with ⟨_,rfl⟩|⟨nu,lit⟩
  · exact Z.pair _ _ Z.zero Z.zero
  obtain ⟨J,h,ec,sc⟩ := sharp_actual_em_old_frame G vc kc uc nu
  have cc : sharpLiteralConstructible V B J.C := by
    have eq : J.C = v 0 := congrFun (h.params V.empty) 2
    exact eq.symm ▸ vc 0
  obtain ⟨R,rc,r⟩ := sharp_inner_frame_def_rows Z J uc cc ec sc
  have eq : W = R := by
    apply V.laws.ext
    intro x
    rw [r,sharp_actual_em_frame_rows J h.root h.codes h.seed lit x]
    refine ⟨fun h' => ⟨?_,h'⟩,And.right⟩
    obtain ⟨c,g,cp,ge,defn⟩ := h'
    exact sharp_inner_row_member Z J uc ec sc (Z.transitive _ _ cc cp) ge defn
  exact eq.symm ▸ rc

theorem sharp_actual_em_inner_graph (G : SharpEMGrammarAt V A v K)
    (vc : ∀ n, sharpLiteralConstructible V B (v n)) (kc : sharpLiteralConstructible V B K)
    (oa : V.Ordinal a) (hF : relativeHistory V (sharpMarkedDefBase V A) a F) :
    sharpLiteralConstructible V B F := by
  obtain ⟨p,compat⟩ := sharp_true_packed_marked_step V A
  have same : sharpPackedMarkedStepBase V p = sharpMarkedDefBase V A :=
    funext fun x => funext fun y => propext (compat x y)
  obtain ⟨q,hq⟩ := sharp_true_packed_marked_step V B
  have ce : sharpPackedConstructible V q = sharpLiteralConstructible V B := by
    funext x
    apply propext
    unfold sharpPackedConstructible sharpLiteralConstructible
    rw [show sharpPackedMarkedStepBase V q = sharpMarkedDefBase V B from
      funext fun x => funext fun y => propext (hq x y)]
  obtain ⟨Bad,rb⟩ := V.cut (V.succ a) (push p (V.env q))
    (fun s => ∃ H, relativeHistory V (sharpPackedMarkedStepBase V (s 1)) (s 0) H ∧
      ¬ sharpPackedConstructible V (s 2) H)
    (D.some ((relative_history_parameter_definable (sharp_packed_marked_step_base_definable V)
      2 1 0).both (sharp_packed_constructible_definable V 3 0).neg))
  change ∀ i, V.mem i Bad ↔ V.mem i (V.succ a) ∧ ∃ H,
    relativeHistory V (sharpPackedMarkedStepBase V p) i H ∧ ¬ sharpPackedConstructible V q H at rb
  rw [same,ce] at rb
  refine Classical.byContradiction fun no => ?_
  have bad := (rb a).mpr ⟨(V.mem_succ _ _).mpr (.inr rfl),F,hF,no⟩
  obtain ⟨i,ib,min⟩ := V.laws.foundation Bad (nonempty_set bad)
  obtain ⟨ia,H,hH,hbad⟩ := (rb i).mp ib
  have oi := ord_mem (sharp_succ_ordinal oa) ia
  apply hbad
  have unique (u x y : V.obj) (l : sharpMarkedDefBase V A u x) (r : sharpMarkedDefBase V A u y) : x = y := by
    obtain ⟨_,_,one⟩ := sharp_marked_def_base_exists_unique V A u
    exact (one _ l).trans (one _ r).symm
  refine sharp_history_advance (sharp_actual_em_inner_zf V B) unique
    (fun _ _ => sharp_actual_em_inner_step_closed G vc kc) v vc
    (fun _ _ h h' => sharp_actual_em_inner_history G vc kc h h') oi hH ?_
  intro j ji
  obtain ⟨R,r⟩ := sharp_actual_marked_history_base V A j (ord_mem oi ji)
  exact ⟨R,Classical.byContradiction fun fail => min _ ji
    ((rb j).mpr ⟨(sharp_succ_ordinal oa).1 _ ia _ ji,R,r,fail⟩),r⟩

def sharpEMLevelSyntax : Formula :=
  sharpFEx (sharpFAnd (sharpRename (push 0 (fun i => i+2)) sharpFNewHistory)
    (sharpBAtPair 0 2 1).compile)

/-- An ordinary formula in L[A] naming the ambient marked level.
The witness graph lies in L[A] by induction on the set of bad indices. -/
theorem sharp_actual_em_inner_level (G : SharpEMGrammarAt V A v K)
    (vc : ∀ n, sharpLiteralConstructible V B (v n)) (kc : sharpLiteralConstructible V B K)
    (oa : V.Ordinal a) (uc : sharpLiteralConstructible V B U) :
    sharpClassSat V.mem (sharpLiteralConstructible V B) (push U (push a v)) sharpEMLevelSyntax ↔
      relativeLast V (sharpMarkedDefBase V A) a U := by
  let I := sharpLiteralConstructible V B
  have Z := sharp_actual_em_inner_zf V B
  have read (F : V.obj) (fc : I F) :
      sharpClassSat V.mem I (push F (push U (push a v)))
        (sharpFAnd (sharpRename (push 0 (fun i => i+2)) sharpFNewHistory)
          (sharpBAtPair 0 2 1).compile) ↔
        relativeHistory V (sharpMarkedDefBase V A) a F ∧ V.atPair F a U := by
    let t := push F (push U (push a v))
    have slots : t ∘ push 0 (fun i => i+2) = push F (push a v) := by
      funext n
      rcases n with _|_|n <;> rfl
    have tc := sharp_inner_env_push (sharp_inner_env_push (sharp_inner_env_push vc (Z.ordinals _ oa)) uc) fc
    rw [sharp_sat_and_class]
    refine and_congr ((sharp_class_rename V.mem I _ _ t).trans ?_)
      (((sharpBAtPair 0 2 1).absolute I Z.transitive t tc).trans (sharp_bat_pair_sat _ _ _ _))
    rw [slots]
    exact sharp_actual_em_inner_history G vc kc oa fc
  unfold sharpEMLevelSyntax
  rw [sharp_sat_exist_class]
  refine ⟨fun ⟨F,fc,h⟩ => ⟨F,(read F fc).mp h⟩,?_⟩
  rintro ⟨F,h,l⟩
  have fc := sharp_actual_em_inner_graph G vc kc oa h
  exact ⟨F,fc,(read F fc).mpr ⟨h,l⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
