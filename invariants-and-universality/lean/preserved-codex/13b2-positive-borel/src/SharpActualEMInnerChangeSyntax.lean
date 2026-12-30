import SharpActualEMInnerPair

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {I : V.obj → Prop}

/-- Under the three row quantifiers the environment begins with d,a,c,U,b,x,y,j.
Reading the two values adds w,u,h at the front, with u from a and w from d. -/
private def emChangeValue : SharpBoundedFormula :=
  .or (.and (.eq 1 0) (.or (.eq 1 19) (.mem 1 7))) (.and (.eq 1 8) (.eq 0 9))

private def emChangeGuard : SharpBoundedFormula :=
  .allMem 9 (.allMem 4 (.allMem 5
    (.imp (sharpBAtPair 4 2 1) (.imp (sharpBAtPair 3 2 0) emChangeValue))))

private theorem emChangeGuard_sat (s : Nat → V.obj)
    (am : V.Map (s 1) (s 9) (s 3)) (dm : V.Map (s 0) (s 9) (s 3)) :
    emChangeGuard.sat V s ↔ ∀ h, V.mem h (s 9) →
      (V.app (s 1) h = V.app (s 0) h ∧
        (V.app (s 1) h = s 16 ∨ V.mem (V.app (s 1) h) (s 4))) ∨
      (V.app (s 1) h = s 5 ∧ V.app (s 0) h = s 6) := by
  let t (h u w : V.obj) := push w (push u (push h s))
  have value (h u w : V.obj) : emChangeValue.sat V (t h u w) ↔
      (u = w ∧ (u = s 16 ∨ V.mem u (s 4))) ∨ (u = s 5 ∧ w = s 6) := by
    unfold emChangeValue
    simp only [SharpBoundedFormula.sat_or,SharpBoundedFormula.sat_and]
    rfl
  change (∀ h, V.mem h (s 9) → ∀ u, V.mem u (s 3) → ∀ w, V.mem w (s 3) →
    (sharpBAtPair 4 2 1).sat V (t h u w) → (sharpBAtPair 3 2 0).sat V (t h u w) →
    emChangeValue.sat V (t h u w)) ↔ _
  constructor
  · intro g h hw
    obtain ⟨au,ha⟩ := am.2 _ hw
    obtain ⟨du,hd⟩ := dm.2 _ hw
    exact (value h _ _).mp (g h hw _ au _ du
      ((sharp_bat_pair_sat _ _ _ _).mpr ha) ((sharp_bat_pair_sat _ _ _ _).mpr hd))
  · intro g h hw u _ w _ ha hd
    have au : V.atPair (s 1) h u := (sharp_bat_pair_sat _ _ _ _).mp ha
    have dw : V.atPair (s 0) h w := (sharp_bat_pair_sat _ _ _ _).mp hd
    apply (value h u w).mpr
    rw [← map_at am au,← map_at dm dw]
    exact g _ hw

/-- Redirect a single truth probe to the ordered pair formed with the
assignment in slot r. The ordered pair itself is quantified in I. -/
private def emChangeBit (r : Nat) : Formula :=
  sharpFEx (sharpFAnd (sharpBOrdered 0 3 (r+1)).compile
    (sharpRename (push 0 (push 4 (fun n => n+9))) sharpEMInnerTruthSyntax))

private theorem emChangeBit_sat (z : SharpActualInnerZF V I) (s : Nat → V.obj)
    (sc : ∀ n, I (s n)) (r : Nat) :
    sharpClassSat V.mem I s (emChangeBit r) ↔
      sharpClassSat V.mem I (push (V.ordered (s 2) (s r)) (push (s 3) (fun n => s (n+8))))
        sharpEMInnerTruthSyntax := by
  have pair (e : V.obj) (ec : I e) :
      sharpClassSat V.mem I (push e s) (sharpBOrdered 0 3 (r+1)).compile ↔
        e = V.ordered (s 2) (s r) :=
    ((sharpBOrdered 0 3 (r+1)).absolute I z.transitive _ (sharp_inner_env_push sc ec)).trans
      (sharp_bordered_sat _ _ _ _)
  have oc : I (V.ordered (s 2) (s r)) :=
    z.pair _ _ (z.pair _ _ (sc 2) (sc 2)) (z.pair _ _ (sc 2) (sc r))
  have slots (e : V.obj) : push e s ∘ push 0 (push 4 (fun n => n+9)) =
      push e (push (s 3) (fun n => s (n+8))) := by
    funext n
    rcases n with _|_|n <;> rfl
  unfold emChangeBit
  simp only [sharp_sat_exist_class,sharp_sat_and_class,sharp_class_rename,slots]
  constructor
  · rintro ⟨e,ec,eq,bit⟩
    obtain rfl := (pair _ ec).mp eq
    exact bit
  · exact fun bit => ⟨_,oc,(pair _ oc).mpr rfl,bit⟩

private def emChangeComparison : Formula :=
  .imp (sharpBMap 1 9 3).compile (.imp (sharpBMap 0 9 3).compile
    (.imp emChangeGuard.compile (sharpFIff (emChangeBit 1) (emChangeBit 0))))

private theorem emChangeComparison_sat (z : SharpActualInnerZF V I)
    (s : Nat → V.obj) (sc : ∀ n, I (s n)) :
    sharpClassSat V.mem I s emChangeComparison ↔
      V.Map (s 1) (s 9) (s 3) → V.Map (s 0) (s 9) (s 3) →
      (∀ h, V.mem h (s 9) →
        (V.app (s 1) h = V.app (s 0) h ∧
          (V.app (s 1) h = s 16 ∨ V.mem (V.app (s 1) h) (s 4))) ∨
        (V.app (s 1) h = s 5 ∧ V.app (s 0) h = s 6)) →
      (sharpClassSat V.mem I (push (V.ordered (s 2) (s 1)) (push (s 3) (fun n => s (n+8))))
        sharpEMInnerTruthSyntax ↔
       sharpClassSat V.mem I (push (V.ordered (s 2) (s 0)) (push (s 3) (fun n => s (n+8))))
        sharpEMInnerTruthSyntax) := by
  change (sharpClassSat V.mem I s (sharpBMap 1 9 3).compile →
    sharpClassSat V.mem I s (sharpBMap 0 9 3).compile →
    sharpClassSat V.mem I s emChangeGuard.compile →
    sharpClassSat V.mem I s (sharpFIff (emChangeBit 1) (emChangeBit 0))) ↔ _
  rw [(sharpBMap 1 9 3).absolute I z.transitive s sc,sharp_bmap_sat,
    (sharpBMap 0 9 3).absolute I z.transitive s sc,sharp_bmap_sat,
    emChangeGuard.absolute I z.transitive s sc,sharp_class_iff]
  refine imp_congr_right fun am => imp_congr_right fun dm => ?_
  exact imp_congr (emChangeGuard_sat s am dm)
    (iff_congr (emChangeBit_sat z s sc 1) (emChangeBit_sat z s sc 0))

private def emChangeRows : Formula :=
  .all (.all (.all (.imp (.mem 2 8) emChangeComparison)))

/-- With free slots b,x,y,j followed by the common parameter sequence,
compare all rows differing by a single prescribed change of point. -/
def sharpEMInnerChangeFormula : Formula :=
  sharpFEx (sharpFAnd (sharpRename (push 0 (push 4 (fun n => n+5))) sharpEMLevelSyntax)
    emChangeRows)

theorem sharp_actual_em_inner_change_syntax (z : SharpActualInnerZF V I)
    (v : Nat → V.obj) (vc : ∀ n, I (v n)) (omega : v 1 = V.omega)
    {A b x y j : V.obj} (mark : v 8 = A) (bc : I b) (xc : I x) (yc : I y) (jc : I j) :
    sharpClassSat V.mem I (push b (push x (push y (push j v)))) sharpEMInnerChangeFormula ↔
    ∃ U, I U ∧ sharpClassSat V.mem I (push U (push j v)) sharpEMLevelSyntax ∧
      ∀ c a d, V.mem c (v 0) → I a → I d → V.Map a V.omega U → V.Map d V.omega U →
        (∀ h, V.mem h V.omega →
          (V.app a h = V.app d h ∧ (V.app a h = A ∨ V.mem (V.app a h) b)) ∨
          (V.app a h = x ∧ V.app d h = y)) →
        (sharpClassSat V.mem I (push (V.ordered c a) (push U v)) sharpEMInnerTruthSyntax ↔
         sharpClassSat V.mem I (push (V.ordered c d) (push U v)) sharpEMInnerTruthSyntax) := by
  let s := push b (push x (push y (push j v)))
  have sc : ∀ n, I (s n) :=
    sharp_inner_env_push (sharp_inner_env_push (sharp_inner_env_push (sharp_inner_env_push vc jc)
      yc) xc) bc
  unfold sharpEMInnerChangeFormula
  rw [sharp_sat_exist_class]
  refine exists_congr fun U => and_congr_right fun uc => ?_
  have slots : push U s ∘ push 0 (push 4 (fun n => n+5)) = push U (push j v) := by
    funext n
    rcases n with _|_|n <;> rfl
  rw [sharp_sat_and_class,sharp_class_rename]
  refine and_congr (by rw [show push U (push b (push x (push y (push j v)))) ∘
    push 0 (push 4 (fun n => n+5)) = push U (push j v) from slots]) ?_
  let r (c a d : V.obj) := push d (push a (push c (push U s)))
  have rc {c a d : V.obj} (cc : I c) (ac : I a) (dc : I d) : ∀ n, I (r c a d n) :=
    sharp_inner_env_push (sharp_inner_env_push (sharp_inner_env_push (sharp_inner_env_push sc uc)
      cc) ac) dc
  change (∀ c, I c → ∀ a, I a → ∀ d, I d → V.mem c (v 0) →
    sharpClassSat V.mem I (r c a d) emChangeComparison) ↔ _
  rw [← omega,← mark]
  constructor
  · intro H c a d h ac dc
    have cc := z.transitive _ _ (vc 0) h
    exact (emChangeComparison_sat z _ (rc cc ac dc)).mp (H c cc a ac d dc h)
  · intro H c cc a ac d dc h
    exact (emChangeComparison_sat z _ (rc cc ac dc)).mpr (H c a d h ac dc)

end IU13B2.Dyadic.InternalTree.Loom
