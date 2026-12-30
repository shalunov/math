import SharpMarkedDirectFrame
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U A : V.obj}

def sharpBDirectStep (c a C E U O z EL ER ML MR Mk Par Fl Fr Bdy S : Nat) : SharpBoundedFormula :=
  let atom := sharpBAtomic O U EL ER ML MR Mk Par c a
  let imp := SharpBoundedFormula.someMem C (.someMem (C+1)
    ((sharpBAtPair (Fl+2) (c+2) 1).and ((sharpBAtPair (Fr+2) (c+2) 0).and
      (.imp (sharpBPairMember (S+2) 1 (a+2)) (sharpBPairMember (S+2) 0 (a+2))))))
  let all := (SharpBoundedFormula.someMem C (sharpBAtPair (Bdy+1) (c+1) 0)).and
    (.allMem C (.allMem (E+1) (.allMem (U+2)
      (.imp (sharpBAtPair (Bdy+3) (c+3) 2) (.imp (sharpBAssignmentPush (U+3) (O+3) (z+3) (a+3) 1 0)
        (sharpBPairMember (S+3) 2 1))))))
  atom.or (imp.or all)

def sharpDirectParams (G : SharpTruthFrame V U A) (S c a : V.obj) : Nat → V.obj
  | 0 => c | 1 => a | 2 => G.C | 3 => G.E | 4 => U | 5 => V.omega | 6 => V.empty
  | 7 => G.EL | 8 => G.ER | 9 => G.ML | 10 => G.MR | 11 => G.Mk | 12 => A
  | 13 => G.Fl | 14 => G.Fr | 15 => G.Bdy | _ => S

theorem sharp_bdirect_step_sat (G : SharpTruthFrame V U A) (S c a : V.obj) (ae : V.mem a G.E) :
    (sharpBDirectStep 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16).sat V (sharpDirectParams G S c a) ↔
      sharpFrameDirect G S c a := by
  let w := sharpDirectParams G S c a
  unfold sharpBDirectStep sharpFrameDirect
  rw [SharpBoundedFormula.sat_or,SharpBoundedFormula.sat_or]
  refine or_congr (sharp_batomic_sat w _ _ _ _ _ _ _ _ _ _ rfl (G.env a ae)) (or_congr ?_ ?_)
  · rw [SharpBoundedFormula.sat_someMem]
    have one (d e : V.obj) :
        ((sharpBAtPair 15 2 1).and ((sharpBAtPair 16 2 0).and
          (SharpBoundedFormula.imp (sharpBPairMember 18 1 3) (sharpBPairMember 18 0 3)))).sat V
        (push e (push d w)) ↔ V.atPair G.Fl c d ∧ V.atPair G.Fr c e ∧
          (V.mem (V.ordered d a) S → V.mem (V.ordered e a) S) := by
      rw [SharpBoundedFormula.sat_and,SharpBoundedFormula.sat_and,sharp_bat_pair_sat,sharp_bat_pair_sat]
      exact and_congr_right fun _ => and_congr_right fun _ => imp_congr
        (sharp_bpair_member_sat _ _ _ _) (sharp_bpair_member_sat _ _ _ _)
    exact ⟨fun ⟨d,dc,h⟩ => by
        obtain ⟨e,ec,f⟩ := (SharpBoundedFormula.sat_someMem _ _ _).mp h
        exact ⟨d,e,dc,ec,(one d e).mp f⟩,
      fun ⟨d,e,dc,ec,f⟩ => ⟨d,dc,(SharpBoundedFormula.sat_someMem _ _ _).mpr ⟨e,ec,(one d e).mpr f⟩⟩⟩
  · rw [SharpBoundedFormula.sat_and,SharpBoundedFormula.sat_someMem]
    refine and_congr (exists_congr fun d => and_congr_right fun _ => sharp_bat_pair_sat _ _ _ _) ?_
    change (∀ d, V.mem d G.C → ∀ b, V.mem b G.E → ∀ x, V.mem x U →
      (sharpBAtPair 18 3 2).sat V (push x (push b (push d w))) →
      (sharpBAssignmentPush 7 8 9 4 1 0).sat V (push x (push b (push d w))) →
      (sharpBPairMember 19 2 1).sat V (push x (push b (push d w)))) ↔ _
    have bx (d b x : V.obj) :
      ((sharpBAtPair 18 3 2).sat V (push x (push b (push d w))) →
       (sharpBAssignmentPush 7 8 9 4 1 0).sat V (push x (push b (push d w))) →
       (sharpBPairMember 19 2 1).sat V (push x (push b (push d w)))) ↔
      (V.atPair G.Bdy c d → sharpAssignmentPush V a b x → V.mem (V.ordered d b) S) :=
      imp_congr (sharp_bat_pair_sat _ _ _ _) (imp_congr
        (sharp_bassignment_push_sat _ _ _ _ _ _ _ rfl rfl (G.env a ae)) (sharp_bpair_member_sat _ _ _ _))
    exact ⟨fun h d b x dc be xu => (bx d b x).mp (h d dc b be x xu),
      fun h d dc b be x xu => (bx d b x).mpr (h d b x dc be xu)⟩

end IU13B2.Dyadic.InternalTree.Loom
