import SharpMarkedNewDefRealization
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 36000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}

noncomputable def sharpMarkedCheckedDefParams (M : Presentation O) (g : Generic O S)
    (G : SharpGroundGrammarBank V) (A U W : (extension M g).obj) : Nat → (extension M g).obj
  | 0 => W | 1 => U | 2 => check M g G.C | 3 => (extension M g).omega
  | 4 => (extension M g).empty | 5 => check M g G.EL | 6 => check M g G.ER
  | 7 => check M g G.ML | 8 => check M g G.MR | 9 => check M g G.Mark
  | 10 => A | 11 => check M g G.Fl | 12 => check M g G.Fr
  | 13 => check M g G.Body | _ => (extension M g).empty

theorem sharp_marked_nonempty_def_absolute (M : Presentation O) (g : Generic O S)
    (G : SharpGroundGrammarBank V) {B : V.obj}
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    (gc : sharpLiteralConstructible V B G.data)
    {U A W : (extension M g).obj} (uc : sharpMarkedGenericImage M g B U)
    (ac : sharpMarkedGenericImage M g B A) (wc : sharpMarkedGenericImage M g B W)
    (un : U ≠ (extension M g).empty) :
    sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B)
      (sharpMarkedCheckedDefParams M g G A U W) sharpFNewDef ↔
      sharpLiteralMarkedDef (extension M g) A U W := by
  let E := extension M g
  let I := sharpMarkedGenericImage M g B
  let Z := sharp_marked_name_image_ZF M g pc lc
  let j := check M g
  obtain ⟨J,jC,jEL,jER,jML,jMR,jMk,jFl,jFr,jBdy,root,je,_,js,allE⟩ :=
    sharp_checked_bank_inner_frame_exact M g G pc lc gc uc ac
  have env : ∀ W, sharpNewDefParameters J W = sharpMarkedCheckedDefParams M g G A U W := by
    intro W
    funext n
    rcases n with _|_|_|_|_|_|_|_|_|_|_|_|_|_|n
    all_goals first | rfl | assumption
  have read (x : V.obj) (h : x ∈ [G.P,G.C,G.K,G.EL,G.ER,G.ML,G.MR,G.Mark,G.Fl,G.Fr,G.Body]) :
      I (j x) := sharp_marked_ground_point_in_name_image M g pc
    (sharp_literal_constructible_transitive V B _ _ gc ((sharp_list_set_iff V _ _).mpr h))
  have slots (W : E.obj) (wi : I W) (n : Nat) : I (sharpNewDefParameters J W n) := by
    rw [env]
    rcases n with _|_|_|_|_|_|_|_|_|_|_|_|_|_|n
    · exact wi
    · exact uc
    · exact read G.C (by simp)
    · exact Z.ordinals _ E.omega_ord
    · exact Z.zero
    · exact read G.EL (by simp)
    · exact read G.ER (by simp)
    · exact read G.ML (by simp)
    · exact read G.MR (by simp)
    · exact read G.Mark (by simp)
    · exact ac
    · exact read G.Fl (by simp)
    · exact read G.Fr (by simp)
    · exact read G.Body (by simp)
    · exact Z.zero
  rw [← env W,sharp_fnew_def_on_actual_frame Z J root W je js (slots W wc) allE]
  refine ⟨fun h => ?_,fun h => sharp_marked_new_def_step_rows M g G pc lc gc uc h J jC root je js allE⟩
  obtain ⟨W',hw,_⟩ := sharp_literal_marked_def_exists_unique E A U
  have hwc := sharp_marked_new_def_step_closed M g G pc lc gc uc ac (.inr ⟨un,hw⟩)
  have rows := sharp_marked_new_def_step_rows M g G pc lc gc uc hw J jC root je js allE
  have same : W = W' := E.laws.ext _ _ fun x => (h x).trans (rows x).symm
  exact same.symm ▸ hw

def sharpFNewBaseStep : Formula :=
  sharpFAnd
    (.imp (.eq 1 4) (((SharpBoundedFormula.mem 4 0).and (.allMem 0 (.eq 0 5))).compile))
    (.imp (sharpFNot (.eq 1 4)) sharpFNewDef)

theorem sharp_marked_new_base_step_absolute (M : Presentation O) (g : Generic O S)
    (G : SharpGroundGrammarBank V) {B : V.obj}
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    (gc : sharpLiteralConstructible V B G.data)
    {U A W : (extension M g).obj} (uc : sharpMarkedGenericImage M g B U)
    (ac : sharpMarkedGenericImage M g B A) (wc : sharpMarkedGenericImage M g B W) :
    sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B)
      (sharpMarkedCheckedDefParams M g G A U W) sharpFNewBaseStep ↔
      sharpMarkedDefBase (extension M g) A U W := by
  let E := extension M g
  let I := sharpMarkedGenericImage M g B
  let Z := sharp_marked_name_image_ZF M g pc lc
  let j := check M g
  let s := sharpMarkedCheckedDefParams M g G A U W
  have read (x : V.obj) (h : x ∈ [G.P,G.C,G.K,G.EL,G.ER,G.ML,G.MR,G.Mark,G.Fl,G.Fr,G.Body]) :
      I (j x) := sharp_marked_ground_point_in_name_image M g pc
    (sharp_literal_constructible_transitive V B _ _ gc ((sharp_list_set_iff V _ _).mpr h))
  have slots (n : Nat) : I (s n) := by
    rcases n with _|_|_|_|_|_|_|_|_|_|_|_|_|_|n
    · exact wc
    · exact uc
    · exact read G.C (by simp)
    · exact Z.ordinals _ E.omega_ord
    · exact Z.zero
    · exact read G.EL (by simp)
    · exact read G.ER (by simp)
    · exact read G.ML (by simp)
    · exact read G.MR (by simp)
    · exact read G.Mark (by simp)
    · exact ac
    · exact read G.Fl (by simp)
    · exact read G.Fr (by simp)
    · exact read G.Body (by simp)
    · exact Z.zero
  have base : sharpClassSat E.mem I s
      (((SharpBoundedFormula.mem 4 0).and (.allMem 0 (.eq 0 5))).compile) ↔ W = E.singleton E.empty := by
    rw [SharpBoundedFormula.absolute _ I Z.transitive s slots, SharpBoundedFormula.sat_and]
    change (E.mem E.empty W ∧ ∀ x, E.mem x W → x = E.empty) ↔ _
    exact ⟨fun ⟨h,j⟩ => E.laws.ext _ _ fun x => ⟨fun hx =>
      (E.laws.pair_spec _ _ _).mpr (.inl (j x hx)),fun hx =>
      ((E.laws.pair_spec _ _ _).mp hx).elim (fun eq => eq.symm ▸ h) (fun eq => eq.symm ▸ h)⟩,
      fun h => by subst W; exact ⟨(E.laws.pair_spec _ _ _).mpr (.inl rfl),fun x hx =>
        ((E.laws.pair_spec _ _ _).mp hx).elim id id⟩⟩
  unfold sharpFNewBaseStep
  rw [sharp_sat_and_class]
  change ((U = E.empty → _) ∧ (U ≠ E.empty → sharpClassSat E.mem I s sharpFNewDef)) ↔ _
  rw [base]
  by_cases un : U = E.empty
  · exact ⟨fun h => .inl ⟨un,h.1 un⟩,fun h => ⟨fun _ => h.elim And.right (fun d => (d.1 un).elim),
      fun x => (x un).elim⟩⟩
  · have h := sharp_marked_nonempty_def_absolute M g G pc lc gc uc ac wc un
    exact ⟨fun j => .inr ⟨un,h.mp (j.2 un)⟩,fun j => ⟨fun z => (un z).elim,
      fun _ => h.mpr (j.elim (fun z => (un z.1).elim) And.right)⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
