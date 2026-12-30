import SharpActualEMTicketR3Prelude
import SharpMarkedBankFrame
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {I : V.obj → Prop} {U Par : V.obj}

def sharpBPairMember (S a b : Nat) : SharpBoundedFormula :=
  .someMem S (sharpBOrdered 0 (a+1) (b+1))

theorem sharp_bpair_member_sat (s : Nat → V.obj) (S a b : Nat) :
    (sharpBPairMember S a b).sat V s ↔ V.mem (V.ordered (s a) (s b)) (s S) := by
  unfold sharpBPairMember
  rw [SharpBoundedFormula.sat_someMem]
  exact ⟨fun ⟨t,ht,r⟩ => ((sharp_bordered_sat _ _ _ _).mp r) ▸ ht,
    fun h => ⟨_,h,(sharp_bordered_sat _ _ _ _).mpr rfl⟩⟩

def sharpBInnerDef : SharpBoundedFormula :=
  .someMem 2 (.someMem 4 (.allMem 3
    (sharpBIff (.mem 0 3) (.someMem 6
      ((sharpBAssignmentPush 5 9 10 2 0 1).and (sharpBPairMember 8 3 0))))))

theorem sharp_binner_def_sat (J : SharpTruthFrame V U Par) {B : V.obj} (sub : V.sub B U) :
    sharpBInnerDef.sat V (push B (push U (push J.C (push J.E (push J.S (push V.omega (V.env V.empty))))))) ↔
      ∃ c a, V.mem c J.C ∧ V.mem a J.E ∧ sharpFrameDefines J c a B := by
  let s := push B (push U (push J.C (push J.E (push J.S (push V.omega (V.env V.empty))))))
  change sharpBInnerDef.sat V s ↔ _
  unfold sharpBInnerDef sharpFrameDefines
  simp only [SharpBoundedFormula.sat_someMem]
  have read (c a x : V.obj) (ae : V.mem a J.E) :
      (sharpBIff (.mem 0 3) (.someMem 6
        ((sharpBAssignmentPush 5 9 10 2 0 1).and (sharpBPairMember 8 3 0)))).sat V (push x (push a (push c s))) ↔
      (V.mem x B ↔ ∃ t, V.mem t J.E ∧ sharpAssignmentPush V a t x ∧ V.mem (V.ordered c t) J.S) := by
    rw [sharp_biff_sat,SharpBoundedFormula.sat_someMem]
    refine iff_congr Iff.rfl (exists_congr fun t => and_congr_right fun _ => ?_)
    rw [SharpBoundedFormula.sat_and]
    exact and_congr (sharp_bassignment_push_sat _ _ _ _ _ _ _ rfl rfl (J.env a ae))
      (sharp_bpair_member_sat _ _ _ _)
  constructor
  · rintro ⟨c,cc,a,ae,h⟩
    refine ⟨c,a,cc,ae,fun x => ?_⟩
    constructor
    · intro xb
      have xu := sub x xb
      exact ⟨xu,((read c a x ae).mp (h x xu)).mp xb⟩
    · rintro ⟨xu,t⟩
      exact ((read c a x ae).mp (h x xu)).mpr t
  · rintro ⟨c,a,cc,ae,h⟩
    exact ⟨c,cc,a,ae,fun x xu => (read c a x ae).mpr ((h x).trans ⟨And.right,fun j => ⟨xu,j⟩⟩)⟩

theorem sharp_inner_frame_def_rows (Z : SharpActualInnerZF V I)
    (J : SharpTruthFrame V U Par) (uc : I U) (cc : I J.C) (ec : I J.E) (sc : I J.S) :
    ∃ W, I W ∧ ∀ B, V.mem B W ↔ I B ∧
      ∃ c a, V.mem c J.C ∧ V.mem a J.E ∧ sharpFrameDefines J c a B := by
  obtain ⟨R,rc,rR⟩ := Z.power U uc
  let s := push U (push J.C (push J.E (push J.S (push V.omega (V.env V.empty)))))
  have ac (n : Nat) : I (s n) := by
    rcases n with _|_|_|_|_|n
    · exact uc
    · exact cc
    · exact ec
    · exact sc
    · exact Z.ordinals _ V.omega_ord
    · exact Z.zero
  obtain ⟨W,wc,rw⟩ := sharp_inner_bounded_separation Z rc sharpBInnerDef s ac
  refine ⟨W,wc,fun B => ?_⟩
  rw [rw,rR]
  refine ⟨fun ⟨⟨bc,sub⟩,read⟩ => ⟨bc,(sharp_binner_def_sat J sub).mp read⟩,
    fun ⟨bc,c,a,cC,aE,read⟩ => ?_⟩
  have sub : V.sub B U := fun x h => ((read x).mp h).1
  exact ⟨⟨bc,sub⟩,(sharp_binner_def_sat J sub).mpr ⟨c,a,cC,aE,read⟩⟩

theorem sharp_inner_row_member (Z : SharpActualInnerZF V I)
    (J : SharpTruthFrame V U Par) (uc : I U) (ec : I J.E) (sc : I J.S)
    {c a B : V.obj} (cc : I c) (ae : V.mem a J.E) (r : sharpFrameDefines J c a B) : I B := by
  have ac := Z.transitive _ _ ec ae
  let s := push J.E (push U (push J.S (push V.omega (push V.empty (push c (V.env a))))))
  have sv (i : Nat) : I (s i) := by
    rcases i with _|_|_|_|_|_|i
    · exact ec
    · exact uc
    · exact sc
    · exact Z.ordinals _ V.omega_ord
    · exact Z.zero
    · exact cc
    · exact ac
  let test : SharpBoundedFormula := .someMem 1
    ((sharpBAssignmentPush 3 5 6 8 0 1).and (sharpBPairMember 4 7 0))
  obtain ⟨B',bc,rb⟩ := sharp_inner_bounded_separation Z uc test s sv
  have eq : B = B' := V.laws.ext _ _ fun x => by
    rw [r x,rb x]
    refine and_congr_right fun _ => ?_
    unfold test
    rw [SharpBoundedFormula.sat_someMem]
    refine exists_congr fun t => and_congr_right fun _ => ?_
    rw [SharpBoundedFormula.sat_and]
    exact (and_congr (sharp_bassignment_push_sat (push t (push x s)) 3 5 6 8 0 1 rfl rfl (J.env _ ae))
      (sharp_bpair_member_sat (push t (push x s)) 4 7 0)).symm
  exact eq.symm ▸ bc

end IU13B2.Dyadic.InternalTree.Loom
