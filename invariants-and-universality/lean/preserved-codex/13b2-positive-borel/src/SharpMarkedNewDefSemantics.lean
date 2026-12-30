import SharpMarkedNewDefFormula
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {I : V.obj → Prop} {U A : V.obj}

def sharpNewFrameParams (J : SharpTruthFrame V U A) (S W : V.obj) : Nat → V.obj
  | 0 => S | 1 => J.E | 2 => W | 3 => U | 4 => J.C
  | 5 => V.omega | 6 => V.empty | 7 => J.EL | 8 => J.ER
  | 9 => J.ML | 10 => J.MR | 11 => J.Mk | 12 => A
  | 13 => J.Fl | 14 => J.Fr | 15 => J.Bdy | _ => V.empty

theorem sharp_bnew_support_on_frame (J : SharpTruthFrame V U A) (S W : V.obj) :
    sharpBNewSupport.sat V (sharpNewFrameParams J S W) ↔ V.sub S J.D := by
  rw [sharp_bnew_support_sat]
  exact forall_congr' fun p => imp_congr_right fun _ => (show _ ↔ _ from ⟨fun ⟨c,cc,a,ae,h⟩ => (J.nodes p).mpr ⟨c,a,cc,ae,h⟩,fun h => by obtain ⟨c,a,cc,ae,h⟩ := (J.nodes p).mp h; exact ⟨c,cc,a,ae,h⟩⟩)

theorem sharp_bnew_equations_on_frame (J : SharpTruthFrame V U A) (S W : V.obj) :
    sharpBNewEquations.sat V (sharpNewFrameParams J S W) ↔
      ∀ c a, V.mem c J.C → V.mem a J.E →
        (V.mem (V.ordered c a) S ↔ sharpFrameDirect J S c a) := by
  change (∀ c, V.mem c J.C → ∀ a, V.mem a J.E →
    (sharpBIff (sharpBPairMember 2 1 0)
      (sharpBDirectStep 1 0 6 3 5 7 8 9 10 11 12 13 14 15 16 17 2)).sat V
        (push a (push c (sharpNewFrameParams J S W)))) ↔ _
  have local_iff (c a : V.obj) (ae : V.mem a J.E) :
      (sharpBIff (sharpBPairMember 2 1 0)
      (sharpBDirectStep 1 0 6 3 5 7 8 9 10 11 12 13 14 15 16 17 2)).sat V
        (push a (push c (sharpNewFrameParams J S W))) ↔
        (V.mem (V.ordered c a) S ↔ sharpFrameDirect J S c a) := by
    rw [sharp_biff_sat,sharp_bpair_member_sat]
    refine iff_congr Iff.rfl ?_
    let t := push a (push c (sharpNewFrameParams J S W))
    let f : Nat → Nat
      | 0 => 1 | 1 => 0 | 2 => 6 | 3 => 3 | 4 => 5 | 5 => 7 | 6 => 8
      | 7 => 9 | 8 => 10 | 9 => 11 | 10 => 12 | 11 => 13 | 12 => 14
      | 13 => 15 | 14 => 16 | 15 => 17 | _ => 2
    have rs : (sharpBDirectStep 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16).rename f =
        sharpBDirectStep 1 0 6 3 5 7 8 9 10 11 12 13 14 15 16 17 2 := rfl
    have ss : t ∘ f = sharpDirectParams J S c a := by
      funext n
      rcases n with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|n <;> rfl
    change (sharpBDirectStep 1 0 6 3 5 7 8 9 10 11 12 13 14 15 16 17 2).sat V t ↔ _
    rw [← rs,SharpBoundedFormula.rename_sat,ss]
    exact sharp_bdirect_step_sat J S c a ae
  exact ⟨fun h c a cc ae => (local_iff c a ae).mp (h c cc a ae),
    fun h c cc a ae => (local_iff c a ae).mpr (h c a cc ae)⟩

theorem sharp_fnew_rows_on_frame (Z : SharpActualInnerZF V I)
    (J : SharpTruthFrame V U A) (W : V.obj) (sc : ∀ k, I (sharpNewFrameParams J J.S W k)) :
    sharpClassSat V.mem I (sharpNewFrameParams J J.S W) sharpFNewRows ↔
      ∀ x, V.mem x W ↔ I x ∧
        ∃ c a, V.mem c J.C ∧ V.mem a J.E ∧ sharpFrameDefines J c a x := by
  let s := sharpNewFrameParams J J.S W
  have one (x : V.obj) (xc : I x) :
      sharpClassSat V.mem I (push x s) (sharpFIff (.mem 0 3)
        (sharpFAnd (SharpBoundedFormula.allMem 0 (.mem 0 5)).compile
          (sharpBInnerDef.rename sharpNewDefRowSlots).compile)) ↔
      (V.mem x W ↔ ∃ c a, V.mem c J.C ∧ V.mem a J.E ∧ sharpFrameDefines J c a x) := by
    let t := push x s
    have tc (i : Nat) : I (t i) := by
      cases i with | zero => exact xc | succ i => exact sc i
    have tests : sharpClassSat V.mem I t
        (sharpFAnd (SharpBoundedFormula.allMem 0 (.mem 0 5)).compile
          (sharpBInnerDef.rename sharpNewDefRowSlots).compile) ↔
        ∃ c a, V.mem c J.C ∧ V.mem a J.E ∧ sharpFrameDefines J c a x := by
      rw [sharp_sat_and_class, (SharpBoundedFormula.allMem 0 (.mem 0 5)).absolute I Z.transitive t tc,
        (sharpBInnerDef.rename sharpNewDefRowSlots).absolute I Z.transitive t tc, SharpBoundedFormula.rename_sat]
      change (V.sub x U ∧ sharpBInnerDef.sat V (t ∘ sharpNewDefRowSlots)) ↔ _
      have tt : t ∘ sharpNewDefRowSlots =
          push x (push U (push J.C (push J.E (push J.S (push V.omega (V.env V.empty)))))) := by
        funext n
        rcases n with _|_|_|_|_|_|n <;> rfl
      rw [tt]
      exact ⟨fun ⟨sub,b⟩ => (sharp_binner_def_sat J sub).mp b,fun ⟨c,a,cc,ae,h⟩ => by
        have sub : V.sub x U := fun k hk => ((h k).mp hk).1
        exact ⟨sub,(sharp_binner_def_sat J sub).mpr ⟨c,a,cc,ae,h⟩⟩⟩
    unfold sharpFIff
    rw [sharp_sat_and_class]
    change ((_ → sharpClassSat V.mem I t _) ∧ (sharpClassSat V.mem I t _ → _)) ↔ _
    rw [tests]
    exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩
  change (∀ x, I x → sharpClassSat V.mem I (push x s) _) ↔ _
  exact ⟨fun h x => ⟨fun hx => by
    have xc := Z.transitive _ _ (sc 2) hx
    exact ⟨xc,((one x xc).mp (h x xc)).mp hx⟩,
    fun ⟨xc,j⟩ => ((one x xc).mp (h x xc)).mpr j⟩,
    fun h x xc => (one x xc).mpr ⟨fun j => ((h x).mp j).2,fun j => (h x).mpr ⟨xc,j⟩⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
