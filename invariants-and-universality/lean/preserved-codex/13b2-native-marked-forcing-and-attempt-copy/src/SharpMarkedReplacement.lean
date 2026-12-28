import SharpMarkedSeparation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

theorem sharp_class_rename {X : Type} (r : X → X → Prop) (C : X → Prop)
    (f : Formula) (ρ : Nat → Nat) (w : Nat → X) :
    sharpClassSat r C w (sharpRename ρ f) ↔ sharpClassSat r C (w ∘ ρ) f := by
  induction f generalizing ρ w with
  | eq i j => rfl
  | mem i j => rfl
  | bot => rfl
  | imp p q hp hq => exact imp_congr (hp _ _) (hq _ _)
  | all p hp =>
    have eq (z : X) : push z w ∘ push 0 (fun i => ρ i+1) = push z (w ∘ ρ) := by
      funext i
      cases i <;> rfl
    exact forall_congr' (fun z => imp_congr Iff.rfl ((hp _ _).trans (by rw [eq z])))

theorem sharp_coded_binary_formula (V : ZFCModel.{0}) (p g x y : Nat) (f : Formula) :
    V.D (fun s => sharpDefSat V p (push (.slot y) (push (.slot x) (fun n => .graph g n))) s f) :=
  sharp_def_sat_def V p _ f

theorem sharp_binary_formula_agrees (V : ZFCModel.{0}) {U g p x y : V.obj}
    (gm : V.Map g V.omega U) (f : Formula) :
    sharpDefSat V 3 (push (.slot 0) (push (.slot 1) (fun n => .graph 2 n)))
      (push y (push x (push g (V.env p)))) f ↔
      sharpClassSat V.mem (sharpPackedConstructible V p) (push y (push x (sharpExternalEnv V g))) f := by
  apply sharp_def_sat_agrees
  intro n z
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ i =>
      change V.atPair g (sharpTag V i) z ↔ z = V.app g (sharpTag V i)
      exact ⟨fun h => (map_at gm h).symm,fun e => e.symm ▸ (gm.2 _ (sharp_tag_natural V i)).2⟩

private def sharpMarkedExists (p : Formula) : Formula := .imp (.all (.imp p .bot)) .bot

theorem sharp_marked_class_exists (V : ZFCModel.{0}) (C : V.obj → Prop) (s : Nat → V.obj) (p : Formula) :
    sharpClassSat V.mem C s (sharpMarkedExists p) ↔ ∃ x, C x ∧ sharpClassSat V.mem C (push x s) p := by
  classical
  unfold sharpMarkedExists
  simp only [sharpClassSat]
  exact ⟨fun h => Classical.byContradiction (fun n => h (fun x hx hi => n ⟨x,hx,hi⟩)),
    fun ⟨x,hx,hp⟩ n => n x hx hp⟩

private def swapFirst : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n+2 => n+2

private theorem sharp_swap_binders (x y : V.obj) (s : Nat → V.obj) :
    push x (push y s) ∘ swapFirst = push y (push x s) := by
  funext n
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

theorem sharp_marked_replacement (V : ZFCModel.{0}) (Par X : V.obj)
    (Xc : sharpLiteralConstructible V Par X) (f : Formula) (w : Nat → V.obj)
    (wc : ∀ i, i < sharpFreeBound f → sharpLiteralConstructible V Par (w i))
    (function : ∀ x, V.mem x X → ∃ y, sharpLiteralConstructible V Par y ∧
      sharpClassSat V.mem (sharpLiteralConstructible V Par) (push y (push x w)) f ∧
      ∀ z, sharpLiteralConstructible V Par z →
        sharpClassSat V.mem (sharpLiteralConstructible V Par) (push z (push x w)) f → z = y) :
    ∃ Y, sharpLiteralConstructible V Par Y ∧ ∀ y, V.mem y Y ↔
      sharpLiteralConstructible V Par y ∧ ∃ x, V.mem x X ∧
      sharpClassSat V.mem (sharpLiteralConstructible V Par) (push y (push x w)) f := by
  classical
  let k := sharpFreeBound f
  let C := sharpLiteralConstructible V Par
  let T := sharpListSet V (X :: (List.range k).map w)
  have XT : V.mem X T := (sharp_list_set_iff V _ _).mpr List.mem_cons_self
  have wT (i : Nat) (hi : i < k) : V.mem (w i) T :=
    (sharp_list_set_iff V _ _).mpr (List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨i,List.mem_range.mpr hi,rfl⟩))
  have Tc (x : V.obj) (h : V.mem x T) : C x := by
    rcases List.mem_cons.mp ((sharp_list_set_iff V _ _).mp h) with e|h
    · exact e.symm ▸ Xc
    · obtain ⟨i,hi,e⟩ := List.mem_map.mp h
      exact e ▸ wc _ (List.mem_range.mp hi)
  obtain ⟨a,A,oa,rA,tA⟩ := sharp_marked_bounded_collection Tc
  obtain ⟨g,gm,gw⟩ := sharp_pad_finite_values (tA _ XT) k w (fun i hi => tA _ (wT _ hi))
  obtain ⟨p,compat⟩ := sharp_true_packed_marked_step V Par
  have same : sharpPackedMarkedStepBase V p = sharpMarkedDefBase V Par :=
    funext fun x => funext fun y => propext (compat x y)
  have ce : sharpPackedConstructible V p = C := by
    funext x
    apply propext
    unfold sharpPackedConstructible C sharpLiteralConstructible
    rw [same]
  have congrEnv (x y : V.obj) (s : Nat → V.obj)
      (h : ∀ i, i < k → s i = w i) :
      sharpClassSat V.mem C (push y (push x s)) f ↔ sharpClassSat V.mem C (push y (push x w)) f := by
    apply sharp_finite_free_vars
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i => exact h _ (by change i < sharpFreeBound f; omega)
  obtain ⟨φ,sem⟩ := (sharp_packed_constructible_definable V 3 0).both
    (sharp_coded_binary_formula V 3 2 1 0 f)
  have read (x y : V.obj) : φ.holds V.mem (push y (push x (push g (V.env p)))) ↔
      C y ∧ sharpClassSat V.mem C (push y (push x w)) f := by
    refine (sem _).trans (and_congr (ce ▸ Iff.rfl) ?_)
    have r := sharp_binary_formula_agrees V (p := p) (x := x) (y := y) gm f
    rw [ce] at r
    exact r.trans (congrEnv _ _ _ gw)
  obtain ⟨R,rR⟩ := V.laws.replacement φ (push g (V.env p)) X (fun x xx => by
    obtain ⟨y,yc,rel,uniq⟩ := function x xx
    refine ⟨y,(read _ _).mpr ⟨yc,rel⟩,fun z hz => ?_⟩
    obtain ⟨zc,zr⟩ := (read _ _).mp hz
    exact uniq _ zc zr)
  have rr (y : V.obj) : V.mem y R ↔
      C y ∧ ∃ x, V.mem x X ∧ sharpClassSat V.mem C (push y (push x w)) f := by
    refine (rR y).trans ?_
    exact ⟨fun ⟨x,xX,h⟩ => let ⟨yc,rel⟩ := (read _ _).mp h; ⟨yc,x,xX,rel⟩,
      fun ⟨yc,x,xX,rel⟩ => ⟨x,xX,(read _ _).mpr ⟨yc,rel⟩⟩⟩
  obtain ⟨b,B,ob,rB,sB⟩ := sharp_marked_bounded_collection (fun y h => ((rr y).mp h).1)
  have Bc := sharp_marked_stage_is_member ob rB
  let w' (i : Nat) := if i < k then w i else X
  have cw' (i : Nat) : C (w' i) := by
    by_cases e : i < k
    · simpa [w',e] using wc _ e
    · simpa [w',e] using Xc
  let req := sharpMarkedExists (sharpOrdAnd (.mem 0 (k+2)) (sharpRename swapFirst f))
  obtain ⟨Y,yc,ry⟩ := sharp_marked_separation V Par B Bc req w' (fun i _ => cw' i)
  refine ⟨Y,yc,fun y => ?_⟩
  have X' : w' k = X := by simp [w']
  have agree (x : V.obj) :
      sharpClassSat V.mem C (push x (push y w')) (sharpRename swapFirst f) ↔
        sharpClassSat V.mem C (push y (push x w)) f := by
    rw [sharp_class_rename,sharp_swap_binders]
    exact congrEnv _ _ _ (fun i hi => by simp [w',hi])
  have reqEq' :
      sharpClassSat V.mem C (push y w') req ↔
        ∃ x, C x ∧ V.mem x X ∧ sharpClassSat V.mem C (push y (push x w)) f := by
    unfold req
    rw [sharp_marked_class_exists]
    apply exists_congr
    intro x
    apply and_congr_right
    intro _
    refine (show sharpClassSat V.mem C (push x (push y w'))
          (sharpOrdAnd (.mem 0 (k+2)) (sharpRename swapFirst f)) ↔
        V.mem x X ∧ sharpClassSat V.mem C (push x (push y w')) (sharpRename swapFirst f) from ?_).trans
      (and_congr_right fun _ => agree x)
    change (¬ (sharpClassSat V.mem C (push x (push y w')) (.mem 0 (k+2)) →
      ¬ sharpClassSat V.mem C (push x (push y w')) (sharpRename swapFirst f))) ↔ _
    simp [sharpClassSat,push,X']
  have tr := sharp_literal_constructible_transitive V Par
  rw [ry,reqEq']
  exact ⟨fun ⟨yb,x,xc,xx,xf⟩ => ⟨tr _ _ Bc yb,x,xx,xf⟩,
    fun ⟨yh,x,xx,xf⟩ => ⟨sB _ ((rr _).mpr ⟨yh,x,xx,xf⟩),x,tr _ _ Xc xx,xx,xf⟩⟩
end IU13B2.Dyadic.InternalTree.Loom
