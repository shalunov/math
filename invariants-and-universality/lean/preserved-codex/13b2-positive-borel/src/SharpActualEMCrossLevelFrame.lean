import SharpActualEMCrossLevel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {A U i X r : V.obj} {w : Nat → V.obj}

/-- Recover the actual successor instruction before mapping the decoded
history to a history for the external marked Def relation. -/
theorem sharp_actual_em_cross_level_step (g : SharpEMGrammarAt V A w r)
    (d : SharpEMNameDomain V A w U)
    (probe : sharpClassSat V.mem (fun z => V.mem z U) w sharpEMCondensationProbe)
    (oi : V.Ordinal i) (iu : V.mem i U)
    (level : relativeLast V (sharpMarkedDefBase V A) i X) (ne : X ≠ V.empty) :
    ∃ Y, relativeLast V (sharpMarkedDefBase V A) (V.succ i) Y ∧ V.mem X U ∧ V.mem Y U ∧
      sharpClassSat V.mem (fun z => V.mem z U) (push Y (push X w)) sharpFNewDef := by
  let I := fun z => V.mem z U
  have trans (x y : V.obj) (xu : I x) (yx : V.mem y x) : I y := d.tr _ xu _ yx
  unfold sharpEMCondensationProbe at probe
  simp only [sharp_sat_and_class] at probe
  obtain ⟨seed,pushes,sep,s,u,h,_⟩ := probe
  have step := sharp_actual_em_step_sound trans w d.slots g.zero sep
    (fun _ => sharp_actual_em_transitive_frame g d.tr d.slots seed pushes)
  have su := (sharp_actual_em_successor_sentence trans w d.slots).mp s
  have un := (sharp_actual_em_union_sentence trans w d.slots).mp u
  have os := sharp_em_succ_ordinal oi
  have si := su i iu
  obtain ⟨F,fu,sat⟩ := (sharp_sat_exist_class _ _ _ _).mp
    (h (V.succ i) si ((sharp_bounded_ord_truth d.tr si w).mpr os))
  have raw := (sharp_actual_em_history_decode trans su un w d.slots si fu).mp sat
  have real := sharp_actual_em_history_map trans fu step raw
  obtain ⟨H,hH,hX⟩ := level
  obtain ⟨_,_,rfl,m,rule⟩ := raw
  have is' := (V.mem_succ i i).mpr (.inr rfl)
  have fx : V.atPair F i X := by
    have a := (m.2 i ((V.mem_succ _ i).mpr (.inl is'))).2
    exact sharp_marked_histories_overlap os oi real hH _ _ _ a hX ▸ a
  have fy := (m.2 (V.succ i) ((V.mem_succ _ _).mpr (.inr rfl))).2
  have xu := sharp_actual_em_graph_value trans fu fx
  have yu := sharp_actual_em_graph_value trans fu fy
  have inst := (rule _ _ fy).1 i X is' rfl fx
  refine ⟨_,⟨F,real,fy⟩,xu,yu,?_⟩
  exact (((sharp_actual_em_base_cases trans w d.slots g.zero xu yu).mp inst).resolve_left
    (fun e => ne e.1)).2

/-- This restricted frame contains exactly the assignments in the
carrier. Its two stocks are themselves elements of the carrier. -/
theorem sharp_actual_em_cross_level_frame (g : SharpEMGrammarAt V A w r)
    (d : SharpEMNameDomain V A w U)
    (probe : sharpClassSat V.mem (fun z => V.mem z U) w sharpEMCondensationProbe)
    (oi : V.Ordinal i) (iu : V.mem i U)
    (level : relativeLast V (sharpMarkedDefBase V A) i X) (ne : X ≠ V.empty) :
    ∃ J : SharpTruthFrame V X A, SharpEMFrameAt V (fun z => V.mem z U) w X A J ∧
      V.mem J.E U ∧ V.mem J.S U := by
  obtain ⟨Y,_,xu,yu,sat⟩ := sharp_actual_em_cross_level_step g d probe oi iu level ne
  unfold sharpEMCondensationProbe at probe
  simp only [sharp_sat_and_class] at probe
  have trans (x y : V.obj) (xu : V.mem x U) (yx : V.mem y x) := d.tr _ xu _ yx
  obtain ⟨J,j⟩ := sharp_actual_em_transitive_frame g d.tr d.slots probe.1 probe.2.1 xu ne
  have ok : ∀ k, V.mem (sharpNewDefParameters J Y k) U := by
    rw [j.params]
    exact sharp_inner_env_push (I := fun z => V.mem z U)
      (sharp_inner_env_push (I := fun z => V.mem z U) d.slots xu) yu
  rw [← j.params] at sat
  have stock := (sharp_actual_em_nonempty_def trans w d.slots probe.2.2.1 J j.root
    j.codes j.seed j.full Y ok).mp sat
  exact ⟨J,j,stock.1,stock.2.1⟩

/-- The prefix binds the assignment stock and then the truth graph. -/
def sharpEMCrossPrefix (φ : Formula) :=
  sharpFEx (sharpFEx (sharpFAnd sharpBNewStock
    (sharpFAnd sharpBNewSupport.compile (sharpFAnd sharpBNewEquations.compile φ))))

theorem sharp_actual_em_cross_prefix (d : SharpEMNameDomain V A w U) (xu : V.mem X U)
    {J : SharpTruthFrame V X A} (j : SharpEMFrameAt V (fun z => V.mem z U) w X A J)
    (eu : V.mem J.E U) (su : V.mem J.S U) {Y : V.obj} (yu : V.mem Y U) (φ : Formula) :
    sharpClassSat V.mem (fun z => V.mem z U) (push Y (push X w)) (sharpEMCrossPrefix φ) ↔
      sharpClassSat V.mem (fun z => V.mem z U) (push J.S (push J.E (push Y (push X w)))) φ := by
  have trans (x y : V.obj) (xu : V.mem x U) (yx : V.mem y x) := d.tr _ xu _ yx
  have ok : ∀ k, V.mem (sharpNewDefParameters J Y k) U := by
    rw [j.params]
    exact sharp_inner_env_push (I := fun z => V.mem z U)
      (sharp_inner_env_push (I := fun z => V.mem z U) d.slots xu) yu
  rw [← j.params]
  refine (sharp_actual_em_frame_read trans J j.root Y ok j.full φ).trans ?_
  rw [← sharp_new_frame_candidate]
  exact ⟨fun h => h.2.2,fun h => ⟨eu,su,h⟩⟩

def sharpEMCrossLevelFrameBody : Formula :=
  sharpFAnd sharpBNewStock (sharpFAnd sharpBNewSupport.compile
    (sharpFAnd sharpBNewEquations.compile sharpFNewRows))

/-- The witnesses to the actual successor instruction can be taken
to be the two stocks of the restricted parser itself. -/
theorem sharp_actual_em_cross_level_stocks (g : SharpEMGrammarAt V A w r)
    (d : SharpEMNameDomain V A w U)
    (probe : sharpClassSat V.mem (fun z => V.mem z U) w sharpEMCondensationProbe)
    (oi : V.Ordinal i) (iu : V.mem i U)
    (level : relativeLast V (sharpMarkedDefBase V A) i X) (ne : X ≠ V.empty) :
    ∃ (Y : V.obj) (J : SharpTruthFrame V X A),
      relativeLast V (sharpMarkedDefBase V A) (V.succ i) Y ∧ V.mem X U ∧ V.mem Y U ∧
      SharpEMFrameAt V (fun z => V.mem z U) w X A J ∧ V.mem J.E U ∧ V.mem J.S U ∧
      sharpClassSat V.mem (fun z => V.mem z U) (push J.S (push J.E (push Y (push X w))))
        sharpEMCrossLevelFrameBody := by
  obtain ⟨Y,ly,xu,yu,sat⟩ := sharp_actual_em_cross_level_step g d probe oi iu level ne
  obtain ⟨J,j,eu,su⟩ := sharp_actual_em_cross_level_frame g d probe oi iu level ne
  refine ⟨Y,J,ly,xu,yu,j,eu,su,?_⟩
  apply (sharp_actual_em_cross_prefix d xu j eu su yu sharpEMCrossLevelFrameBody).mp
  unfold sharpFNewDef at sat
  unfold sharpEMCrossPrefix sharpEMCrossLevelFrameBody
  simp only [sharp_sat_exist_class,sharp_sat_and_class] at sat ⊢
  obtain ⟨E,eu',S,su',h,k,l,m⟩ := sat
  exact ⟨E,eu',S,su',h,k,l,h,k,l,m⟩

end IU13B2.Dyadic.InternalTree.Loom
