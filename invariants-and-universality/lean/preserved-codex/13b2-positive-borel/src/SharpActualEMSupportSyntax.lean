import SharpActualEMSupported

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {I : V.obj → Prop}

/-- Under the three row quantifiers the environment begins with d,a,c,U,P,b,x,y,j.
Reading the two values adds w,u,h at the front, with u from a and w from d. -/
private def emSupportValue : SharpBoundedFormula :=
  .or (.and (.eq 1 0) (.or (.eq 1 20) (.or (.mem 1 8) (.mem 1 7)))) (.and (.eq 1 9) (.eq 0 10))

private def emSupportGuard : SharpBoundedFormula :=
  .allMem 10 (.allMem 4 (.allMem 5
    (.imp (sharpBAtPair 4 2 1) (.imp (sharpBAtPair 3 2 0) emSupportValue))))

private theorem emSupportGuard_sat (s : Nat → V.obj)
    (am : V.Map (s 1) (s 10) (s 3)) (dm : V.Map (s 0) (s 10) (s 3)) :
    emSupportGuard.sat V s ↔ ∀ h, V.mem h (s 10) →
      (V.app (s 1) h = V.app (s 0) h ∧
        (V.app (s 1) h = s 17 ∨ V.mem (V.app (s 1) h) (s 5) ∨ V.mem (V.app (s 1) h) (s 4))) ∨
      (V.app (s 1) h = s 6 ∧ V.app (s 0) h = s 7) := by
  let t (h u w : V.obj) := push w (push u (push h s))
  have value (h u w : V.obj) : emSupportValue.sat V (t h u w) ↔
      (u = w ∧ (u = s 17 ∨ V.mem u (s 5) ∨ V.mem u (s 4))) ∨ (u = s 6 ∧ w = s 7) := by
    unfold emSupportValue
    simp only [SharpBoundedFormula.sat_or,SharpBoundedFormula.sat_and]
    rfl
  change (∀ h, V.mem h (s 10) → ∀ u, V.mem u (s 3) → ∀ w, V.mem w (s 3) →
    (sharpBAtPair 4 2 1).sat V (t h u w) → (sharpBAtPair 3 2 0).sat V (t h u w) →
    emSupportValue.sat V (t h u w)) ↔ _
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
private def emSupportBit (r : Nat) : Formula :=
  sharpFEx (sharpFAnd (sharpBOrdered 0 3 (r+1)).compile
    (sharpRename (push 0 (push 4 (fun n => n+10))) sharpEMInnerTruthSyntax))

private theorem emSupportBit_sat (z : SharpActualInnerZF V I) (s : Nat → V.obj)
    (sc : ∀ n, I (s n)) (r : Nat) :
    sharpClassSat V.mem I s (emSupportBit r) ↔
      sharpClassSat V.mem I (push (V.ordered (s 2) (s r)) (push (s 3) (fun n => s (n+9))))
        sharpEMInnerTruthSyntax := by
  have pair (e : V.obj) (ec : I e) :
      sharpClassSat V.mem I (push e s) (sharpBOrdered 0 3 (r+1)).compile ↔
        e = V.ordered (s 2) (s r) :=
    ((sharpBOrdered 0 3 (r+1)).absolute I z.transitive _ (sharp_inner_env_push sc ec)).trans
      (sharp_bordered_sat _ _ _ _)
  have oc : I (V.ordered (s 2) (s r)) :=
    z.pair _ _ (z.pair _ _ (sc 2) (sc 2)) (z.pair _ _ (sc 2) (sc r))
  have slots (e : V.obj) : push e s ∘ push 0 (push 4 (fun n => n+10)) =
      push e (push (s 3) (fun n => s (n+9))) := by
    funext n
    rcases n with _|_|n <;> rfl
  unfold emSupportBit
  simp only [sharp_sat_exist_class,sharp_sat_and_class,sharp_class_rename,slots]
  constructor
  · rintro ⟨e,ec,eq,bit⟩
    obtain rfl := (pair _ ec).mp eq
    exact bit
  · exact fun bit => ⟨_,oc,(pair _ oc).mpr rfl,bit⟩

private def emSupportComparison : Formula :=
  .imp (sharpBMap 1 10 3).compile (.imp (sharpBMap 0 10 3).compile
    (.imp emSupportGuard.compile (sharpFIff (emSupportBit 1) (emSupportBit 0))))

private theorem emSupportComparison_sat (z : SharpActualInnerZF V I)
    (s : Nat → V.obj) (sc : ∀ n, I (s n)) :
    sharpClassSat V.mem I s emSupportComparison ↔
      V.Map (s 1) (s 10) (s 3) → V.Map (s 0) (s 10) (s 3) →
      (∀ h, V.mem h (s 10) →
        (V.app (s 1) h = V.app (s 0) h ∧
          (V.app (s 1) h = s 17 ∨ V.mem (V.app (s 1) h) (s 5) ∨ V.mem (V.app (s 1) h) (s 4))) ∨
        (V.app (s 1) h = s 6 ∧ V.app (s 0) h = s 7)) →
      (sharpClassSat V.mem I (push (V.ordered (s 2) (s 1)) (push (s 3) (fun n => s (n+9))))
        sharpEMInnerTruthSyntax ↔
       sharpClassSat V.mem I (push (V.ordered (s 2) (s 0)) (push (s 3) (fun n => s (n+9))))
        sharpEMInnerTruthSyntax) := by
  change (sharpClassSat V.mem I s (sharpBMap 1 10 3).compile →
    sharpClassSat V.mem I s (sharpBMap 0 10 3).compile →
    sharpClassSat V.mem I s emSupportGuard.compile →
    sharpClassSat V.mem I s (sharpFIff (emSupportBit 1) (emSupportBit 0))) ↔ _
  rw [(sharpBMap 1 10 3).absolute I z.transitive s sc,sharp_bmap_sat,
    (sharpBMap 0 10 3).absolute I z.transitive s sc,sharp_bmap_sat,
    emSupportGuard.absolute I z.transitive s sc,sharp_class_iff]
  refine imp_congr_right fun am => imp_congr_right fun dm => ?_
  exact imp_congr (emSupportGuard_sat s am dm)
    (iff_congr (emSupportBit_sat z s sc 1) (emSupportBit_sat z s sc 0))

private def emSupportRows : Formula :=
  .all (.all (.all (.imp (.mem 2 9) emSupportComparison)))

/-- With free slots P,b,x,y,j followed by the common parameter sequence,
compare all rows changing x into y while keeping the values in P fixed. -/
def sharpEMInnerSupportFormula : Formula :=
  sharpFEx (sharpFAnd (sharpRename (push 0 (push 5 (fun n => n+6))) sharpEMLevelSyntax)
    emSupportRows)

theorem sharp_actual_em_inner_support_syntax (Z : SharpActualInnerZF V I)
    (v : Nat → V.obj) (vc : ∀ n, I (v n)) (omega : v 1 = V.omega)
    {A P b x y j : V.obj} (mark : v 8 = A) (pc : I P) (bc : I b) (xc : I x) (yc : I y) (jc : I j) :
    sharpClassSat V.mem I (push P (push b (push x (push y (push j v))))) sharpEMInnerSupportFormula ↔
    ∃ U, I U ∧ sharpClassSat V.mem I (push U (push j v)) sharpEMLevelSyntax ∧
      ∀ c a d, V.mem c (v 0) → I a → I d → V.Map a V.omega U → V.Map d V.omega U →
        (∀ h, V.mem h V.omega →
          (V.app a h = V.app d h ∧ (V.app a h = A ∨ V.mem (V.app a h) b ∨ V.mem (V.app a h) P)) ∨
          (V.app a h = x ∧ V.app d h = y)) →
        (sharpClassSat V.mem I (push (V.ordered c a) (push U v)) sharpEMInnerTruthSyntax ↔
         sharpClassSat V.mem I (push (V.ordered c d) (push U v)) sharpEMInnerTruthSyntax) := by
  let s := push P (push b (push x (push y (push j v))))
  have sc : ∀ n, I (s n) :=
    sharp_inner_env_push (sharp_inner_env_push (sharp_inner_env_push
      (sharp_inner_env_push (sharp_inner_env_push vc jc) yc) xc) bc) pc
  unfold sharpEMInnerSupportFormula
  rw [sharp_sat_exist_class]
  refine exists_congr fun U => and_congr_right fun uc => ?_
  have slots : push U s ∘ push 0 (push 5 (fun n => n+6)) = push U (push j v) := by
    funext n
    rcases n with _|_|n <;> rfl
  rw [sharp_sat_and_class,sharp_class_rename]
  refine and_congr (by rw [show push U (push P (push b (push x (push y (push j v))))) ∘
    push 0 (push 5 (fun n => n+6)) = push U (push j v) from slots]) ?_
  let r (c a d : V.obj) := push d (push a (push c (push U s)))
  have rc {c a d : V.obj} (cc : I c) (ac : I a) (dc : I d) : ∀ n, I (r c a d n) :=
    sharp_inner_env_push (sharp_inner_env_push (sharp_inner_env_push (sharp_inner_env_push sc uc)
      cc) ac) dc
  change (∀ c, I c → ∀ a, I a → ∀ d, I d → V.mem c (v 0) →
    sharpClassSat V.mem I (r c a d) emSupportComparison) ↔ _
  rw [← omega,← mark]
  constructor
  · intro H c a d h ac dc
    have cc := Z.transitive _ _ (vc 0) h
    exact (emSupportComparison_sat Z _ (rc cc ac dc)).mp (H c cc a ac d dc h)
  · intro H c cc a ac d dc h
    exact (emSupportComparison_sat Z _ (rc cc ac dc)).mpr (H c a d h ac dc)

end IU13B2.Dyadic.InternalTree.Loom
