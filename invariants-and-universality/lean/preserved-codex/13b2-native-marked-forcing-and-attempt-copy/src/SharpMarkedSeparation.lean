import SharpMarkedReflection
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

theorem sharp_pad_finite_values {U d : V.obj} (du : V.mem d U) (k : Nat)
    (w : Nat → V.obj) (h : ∀ i, i < k → V.mem (w i) U) :
    ∃ g, V.Map g V.omega U ∧ ∀ i, i < k → sharpExternalEnv V g i = w i := by
  induction k generalizing w with
  | zero =>
    obtain ⟨g,gm,_⟩ := sharp_constant_assignment V du
    exact ⟨g,gm,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ k ih =>
    obtain ⟨g,gm,gw⟩ := ih (fun n => w (n+1)) (fun i hi => h _ (by omega))
    obtain ⟨b,bm,bp⟩ := sharp_assignment_push_exists (h 0 (by omega)) gm
    refine ⟨b,bm,fun i hi => ?_⟩
    rw [sharp_external_env_push V gm bm bp]
    cases i with
    | zero => rfl
    | succ i =>
      exact gw _ (by omega)

theorem sharp_reflection_plain {Par U : V.obj} (f : Formula)
    (h : ∀ g, V.Map g V.omega U →
      (sharpClassSat V.mem (fun x => V.mem x U) (sharpExternalEnv V g) f ↔
        sharpClassSat V.mem (sharpLiteralConstructible V Par) (sharpExternalEnv V g) f))
    {d : V.obj} (du : V.mem d U) (w : Nat → V.obj) (all : ∀ i, i < sharpFreeBound f → V.mem (w i) U) :
    sharpClassSat V.mem (fun x => V.mem x U) w f ↔
      sharpClassSat V.mem (sharpLiteralConstructible V Par) w f := by
  obtain ⟨g,gm,gw⟩ := sharp_pad_finite_values du (sharpFreeBound f) w all
  exact (sharp_finite_free_vars V.mem (fun x => V.mem x U) f _ _ gw).symm.trans
    ((h g gm).trans (sharp_finite_free_vars V.mem (sharpLiteralConstructible V Par) f _ _ gw))

theorem sharp_marked_separation (V : ZFCModel.{0}) (Par X : V.obj)
    (Xc : sharpLiteralConstructible V Par X) (f : Formula) (w : Nat → V.obj)
    (wc : ∀ i, i < sharpFreeBound f → sharpLiteralConstructible V Par (w i)) :
    ∃ Y, sharpLiteralConstructible V Par Y ∧ ∀ y, V.mem y Y ↔ V.mem y X ∧
      sharpClassSat V.mem (sharpLiteralConstructible V Par) (push y w) f := by
  classical
  let k := sharpFreeBound f
  let T := sharpListSet V (X :: (List.range k).map w)
  have wT (i : Nat) (hi : i < k) : V.mem (w i) T :=
    (sharp_list_set_iff V _ _).mpr (List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨i,List.mem_range.mpr hi,rfl⟩))
  have XT : V.mem X T := (sharp_list_set_iff V _ _).mpr (List.mem_cons_self)
  have Ts (x : V.obj) (xt : V.mem x T) : sharpLiteralConstructible V Par x := by
    rcases List.mem_cons.mp ((sharp_list_set_iff V _ _).mp xt) with e|h
    · exact e.symm ▸ Xc
    · obtain ⟨i,hi,e⟩ := List.mem_map.mp h
      exact e ▸ wc _ (List.mem_range.mp hi)
  obtain ⟨a,A,oa,rA,tA⟩ := sharp_marked_bounded_collection Ts
  obtain ⟨b,B,ob,ab,rB,refl⟩ := sharp_marked_reflection V Par a oa f
  have sB := sharp_marked_last_monotone oa ob rA rB (.inr ab)
  have XB := sB _ (tA _ XT)
  have tr := sharp_marked_stage_transitive ob rB
  let w' (i : Nat) := if i < k then w i else X
  have w'B (i : Nat) : V.mem (w' i) B := by
    by_cases t : i < k
    · simpa [w',t] using sB _ (tA _ (wT i t))
    · simpa [w',t] using XB
  obtain ⟨g,gm,gw⟩ := sharp_pad_finite_values XB (k+1) w' (fun i _ => w'B i)
  obtain ⟨W,rW,st⟩ := sharp_marked_next ob rB
  rcases st with ⟨nil,_⟩|⟨_,st⟩
  · rw [nil] at XB
    exact (V.laws.empty_spec _ XB).elim
  · obtain ⟨Y,yW,ry⟩ := sharp_ordinary_def_row st (sharpOrdAnd (.mem 0 (k+1)) f) gm
    refine ⟨Y,⟨_,W,sharp_succ_ordinal ob,rW,yW⟩,fun y => ?_⟩
    have eqG (i : Nat) (hi : i < k) : sharpExternalEnv V g i = w i :=
      (gw i (by omega)).trans (by simp [w',hi])
    have gX : sharpExternalEnv V g k = X := (gw _ (by omega)).trans (by simp [w'])
    have eqf (C : V.obj → Prop) : sharpClassSat V.mem C (push y (sharpExternalEnv V g)) f ↔
        sharpClassSat V.mem C (push y w) f := by
      apply sharp_finite_free_vars
      intro i hi
      cases i with
      | zero => rfl
      | succ i => exact eqG _ (by change i+1 < k at hi; omega)
    have ag (yu : V.mem y B) :
        sharpClassSat V.mem (fun x => V.mem x B) (push y (sharpExternalEnv V g)) f ↔
          sharpClassSat V.mem (sharpLiteralConstructible V Par) (push y w) f := by
      refine (sharp_reflection_plain f refl XB _ (fun i hi => ?_)).trans (eqf _)
      cases i with
      | zero => exact yu
      | succ i => exact (gm.2 _ (sharp_tag_natural V i)).1
    rw [ry]
    simp only [sharpOrdAnd,sharpClassSat,imp_false,not_imp,not_not,push,gX]
    exact ⟨fun ⟨yb,yx,yf⟩ => ⟨yx,(ag yb).mp yf⟩,
      fun ⟨yx,yf⟩ => ⟨tr _ XB _ yx,yx,(ag (tr _ XB _ yx)).mpr yf⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
