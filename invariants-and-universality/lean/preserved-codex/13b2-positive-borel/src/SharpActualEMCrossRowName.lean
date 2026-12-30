import SharpActualEMCrossRead
import SharpActualEMCrossLevel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
set_option maxHeartbeats 60000000
variable {V : ZFCModel.{0}} {A U W X Z z x c a b t r N P : V.obj}
  {w : Nat → V.obj} {J : SharpTruthFrame V X A}

/-- At z, X, c, a and the grammar slots, read precisely that row of
the internally ranked definition table, with a fresh trial for z. -/
def sharpEMCrossMember : Formula :=
  sharpFAnd (.mem 0 1) (sharpFEx (sharpFEx sharpEMCrossTest))

theorem sharp_actual_em_cross_member (g : SharpEMGrammarAt V A w r)
    (d : SharpEMNameDomain V A w U)
    (xu : V.mem X U) (j : SharpEMFrameAt V (fun z => V.mem z U) w X A J)
    (eu : V.mem J.E U) (su : V.mem J.S U) (cu : V.mem c U)
    (ae : V.mem a J.E) (row : sharpFrameDefines J c a x) (zu : V.mem z U) :
    sharpClassSat V.mem (fun z => V.mem z U)
      (push z (push X (push c (push a w)))) sharpEMCrossMember ↔ V.mem z x := by
  unfold sharpEMCrossMember
  rw [row z,sharp_sat_and_class]
  refine and_congr Iff.rfl ?_
  simp only [sharp_sat_exist_class]
  constructor
  · rintro ⟨b,bu,t,tu,bit⟩
    obtain ⟨rfl,be,pa,yes⟩ :=
      (sharp_actual_em_cross_test g d xu j eu su cu ae zu bu tu).mp bit
    exact ⟨b,be,pa,yes⟩
  · rintro ⟨b,be,pa,yes⟩
    have bu := d.tr _ eu _ be
    have tu := d.tr _ su _ yes
    exact ⟨b,bu,_,tu,(sharp_actual_em_cross_test g d xu j eu su cu ae zu bu tu).mpr
      ⟨rfl,be,pa,yes⟩⟩

noncomputable def sharpEMCrossRowFormula : Formula :=
  .all (sharpFIff (.mem 0 1) (sharpRename (push 0 (fun n => n+2))
    (sharpEMCrossFormula 4 sharpEMCrossMember)))

theorem sharp_actual_em_cross_row_name (p : V.Product V.omega V.omega P)
    (stock : sharpEMPaddedCodes V P (w 0)) (g : SharpEMGrammarAt V A w r)
    (d : SharpEMNameDomain V A w U)
    (xu : V.mem X U) (j : SharpEMFrameAt V (fun z => V.mem z U) w X A J)
    (eu : V.mem J.E U) (su : V.mem J.S U) (cu : V.mem c U)
    (ae : V.mem a J.E) (row : sharpFrameDefines J c a x) (inU : V.mem x U) :
    sharpEMCrossUnique V U x (push X (push c (push a (V.env A)))) sharpEMCrossRowFormula := by
  let I := fun z => V.mem z U
  let s := push X (push c (push a (V.env A)))
  intro y yu
  have one (z) (zu : V.mem z U) :
      sharpClassSat V.mem I (push z (push y s))
        (sharpFIff (.mem 0 1) (sharpRename (push 0 (fun n => n+2))
          (sharpEMCrossFormula 4 sharpEMCrossMember))) ↔ (V.mem z y ↔ V.mem z x) := by
    rw [sharp_class_iff,sharp_actual_em_rename_sat]
    have eq : push z (push y s) ∘ push 0 (fun n => n+2) = push z s := by
      funext n
      cases n <;> rfl
    rw [eq]
    have valid : ∀ n, I (push z s n) :=
      sharp_inner_env_push (sharp_inner_env_push (sharp_inner_env_push (sharp_inner_env_push
        (I := I) (s := V.env A) (fun _ => d.mark) (d.tr _ eu _ ae)) cu) xu) zu
    refine iff_congr Iff.rfl ((sharp_actual_em_cross_formula p stock g d 4 sharpEMCrossMember
      _ (push z (push X (push c (push a w)))) valid rfl ?_ (fun _ => rfl)).trans
        (sharp_actual_em_cross_member g d xu j eu su cu ae row zu))
    rintro (_|_|_|_|n) lt <;> first | rfl | exact (Nat.not_lt_of_ge (Nat.le_add_left 4 n) lt).elim
  constructor
  · intro test
    apply V.laws.ext
    intro z
    exact ⟨fun zy => ((one _ (d.tr _ yu _ zy)).mp (test _ (d.tr _ yu _ zy))).mp zy,
      fun zx => ((one _ (d.tr _ inU _ zx)).mp (test _ (d.tr _ inU _ zx))).mpr zx⟩
  · rintro rfl z zu
    exact (one _ zu).mpr Iff.rfl

end IU13B2.Dyadic.InternalTree.Loom
