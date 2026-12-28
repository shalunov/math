import SharpMarkedCollapseUnion
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 48000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
open IU13B2.Dyadic.Cross
variable {V : ZFCModel.{0}} {Par : V.obj}

def sharpRawHullSlots (H i A E : Nat) : Nat → Nat := push H (push i (push A (fun _ => E)))

theorem sharp_raw_hull_truth (V : ZFCModel.{0}) (p H i A E : Nat) (s : Nat → V.obj) :
    sharpDefSat V p (fun n => .slot (sharpRawHullSlots H i A E n)) s sharpHullFormula ↔
      sharpClassSat V.mem (sharpPackedConstructible V (s p))
        (push (s H) (push (s i) (push (s A) (V.env (s E))))) sharpHullFormula := by
  let ρ := sharpRawHullSlots H i A E
  have eq : s ∘ ρ = push (s H) (push (s i) (push (s A) (V.env (s E)))) := by
    funext n
    cases n with | zero => rfl | succ n => cases n with
      | zero => rfl | succ n => cases n <;> rfl
  rw [← eq]
  exact sharp_def_sat_agrees V p _ s (s ∘ ρ) (fun _ _ => Iff.rfl) _

theorem sharp_marked_actual_roster_in {A E G T : V.obj}
    (ac : sharpLiteralConstructible V Par A) (ec : sharpLiteralConstructible V Par E)
    (gm : V.Map G A T) (onto : V.Onto G A T) (trans : V.isTrans T)
    (edges : sharpRosterEdges V A E G) :
    sharpLiteralConstructible V Par G := by
  let C := sharpLiteralConstructible V Par
  let tr := sharp_literal_constructible_transitive V Par
  obtain ⟨p,compat⟩ := sharp_true_packed_marked_step V Par
  have same : sharpPackedMarkedStepBase V p = sharpMarkedDefBase V Par :=
    funext fun x => funext fun y => propext (compat x y)
  have ce : sharpPackedConstructible V p = C := by
    funext x
    apply propext
    unfold sharpPackedConstructible C sharpLiteralConstructible
    rw [same]
  let BadAt (i : V.obj) := ∃ H F, sharpMarkedHull V Par A E i H ∧
    V.Map F H T ∧ sharpAssignmentAgree V H G F ∧ ¬ C F
  let BadPred (s : Nat → V.obj) := ∃ H F, sharpPackedConstructible V (s 5) H ∧
    sharpDefSat V 7 (fun n => .slot (sharpRawHullSlots 1 2 3 4 n))
      (push F (push H s)) sharpHullFormula ∧
    V.Map F H (s 4) ∧ sharpAssignmentAgree V H (s 3) F ∧
      ¬ sharpPackedConstructible V (s 5) F
  have bd : V.D BadPred := by
    unfold BadPred
    apply D.some
    apply D.some
    exact (sharp_packed_constructible_definable V 7 1).both
      ((sharp_def_sat_def V 7 (fun n => .slot (sharpRawHullSlots 1 2 3 4 n)) sharpHullFormula).both ((D.graph V 0 1 6).both
        ((sharp_assignment_agree_def V 1 5 0).both (sharp_packed_constructible_definable V 7 0).neg)))
  obtain ⟨Bad,rd⟩ := V.cut A (push A (push E (push G (push T (V.env p))))) BadPred bd
  let w (i : V.obj) := push i (push A (push E (push G (push T (V.env p)))))
  change ∀ i, V.mem i Bad ↔ V.mem i A ∧ BadPred (w i) at rd
  have rw_bad (i : V.obj) : V.mem i Bad ↔ V.mem i A ∧ BadAt i := by
    refine (rd _).trans (and_congr_right fun ia => ?_)
    have ic := tr _ _ ac ia
    unfold BadPred BadAt
    apply exists_congr
    intro H
    apply exists_congr
    intro F
    have hv := sharp_raw_hull_truth V 7 1 2 3 4 (push F (push H (w i)))
    change _ ↔ sharpClassSat V.mem (sharpPackedConstructible V p)
      (push H (push i (push A (V.env E)))) sharpHullFormula at hv
    rw [ce] at hv
    change (sharpPackedConstructible V p H ∧ _ ∧ V.Map F H T ∧ sharpAssignmentAgree V H G F ∧
      ¬ sharpPackedConstructible V p F) ↔ _
    rw [ce]
    exact ⟨fun ⟨hc,h,rest⟩ => ⟨(sharp_hull_formula_truth hc ac ec ic).mp (hv.mp h),rest⟩,
      fun ⟨h,rest⟩ => ⟨h.1,hv.mpr ((sharp_hull_formula_truth h.1 ac ec ic).mpr h),rest⟩⟩
  have noBad (i : V.obj) : ¬ V.mem i Bad := by
    intro bad
    obtain ⟨R,rR⟩ := V.cut T (push Bad (V.env G))
      (fun s => ∃ j, V.mem j (s 1) ∧ V.atPair (s 2) j (s 0))
      (D.some ((D.atom V 0 2).both (D.atPair V 3 0 1)))
    change ∀ x, V.mem x R ↔ V.mem x T ∧ ∃ j, V.mem j Bad ∧ V.atPair G j x at rR
    have ia := ((rw_bad _).mp bad).1
    obtain ⟨x,xR,min⟩ := V.laws.foundation R (nonempty_set ((rR _).mpr
      ⟨(gm.2 _ ia).1,i,bad,(gm.2 _ ia).2⟩))
    obtain ⟨_,j,jB,jx⟩ := (rR _).mp xR
    obtain ⟨ja,H,F,hh,fm,ag,no⟩ := (rw_bad _).mp jB
    have prev (k : V.obj) (ka : V.mem k A) (kj : V.atPair E k j) : ¬ V.mem k Bad := by
      intro kb
      have ky := (edges.2 _ _ ka ja).mp kj
      exact min _ (map_at gm jx ▸ ky)
        ((rR _).mpr ⟨(gm.2 _ ka).1,k,kb,(gm.2 _ ka).2⟩)
    apply no
    refine sharp_marked_predecessor_collapse_step ac ec gm onto trans edges hh fm ag ?_
    intro k ka kj
    obtain ⟨B,hb⟩ := sharp_marked_hull_exists ac ec ka
    obtain ⟨A',mA,ag'⟩ := sharp_restrict_assignment gm hb.2.1.1
    have cc : C A' := Classical.byContradiction fun not =>
      prev _ ka kj ((rw_bad _).mpr ⟨ka,B,A',hb,mA,ag',not⟩)
    exact ⟨A',sharp_local_collapse_from_restriction gm onto trans edges hb mA ag' cc⟩
  have full (i : V.obj) (ia : V.mem i A) : ∃ F, sharpMarkedLocalCollapse V Par A E i F := by
    obtain ⟨H,hh⟩ := sharp_marked_hull_exists ac ec ia
    obtain ⟨F,fm,ag⟩ := sharp_restrict_assignment gm hh.2.1.1
    have fc : C F := Classical.byContradiction fun no =>
      noBad _ ((rw_bad _).mpr ⟨ia,H,F,hh,fm,ag,no⟩)
    exact ⟨F,sharp_local_collapse_from_restriction gm onto trans edges hh fm ag fc⟩
  obtain ⟨Q,qc,rq⟩ := sharp_marked_collect_collapse_union ac ec gm onto trans edges ac (fun _ h => h) full
  have eq : Q = G := V.laws.ext _ _ fun z => by
    constructor
    · intro zq
      obtain ⟨_,_,_,_,_,_,_,rfl,h⟩ := (rq _).mp zq
      exact h
    · intro zg
      obtain ⟨i,ia,rfl⟩ := gm.1 _ zg
      obtain ⟨H,hh⟩ := sharp_marked_hull_exists ac ec ia
      exact (rq _).mpr ⟨i,H,i,_,ia,hh,hh.2.2.1,rfl,(gm.2 _ ia).2⟩
  exact eq ▸ qc

theorem sharp_marked_actual_packet_in {α X R β f B T g x : V.obj}
    (tape : Marked V α X R β f B T g x) :
    sharpLiteralConstructible V B x ∧ sharpLiteralConstructible V B g ∧
      sharpLiteralConstructible V B T := by
  obtain ⟨E,ec,re⟩ := sharp_marked_same_tape_decoded_edges tape
  have αc := sharp_literal_constructible_all_ordinals V B tape.addresses.square.1
  have edges : sharpRosterEdges V α E g := by
    constructor
    · intro i j ij
      obtain ⟨i',j',ii,jj,eq,_⟩ := (re _).mp ij
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact ⟨ii,jj⟩
    · intro i j ii jj
      constructor
      · intro ij
        obtain ⟨i',j',ii',jj',eq,m⟩ := (re _).mp ij
        obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
        exact m
      · exact fun m => (re _).mpr ⟨i,j,ii,jj,rfl,m⟩
  have gc := sharp_marked_actual_roster_in αc ec tape.map tape.total tape.trans edges
  obtain ⟨U,uc,ru⟩ := sharp_marked_restricted_range αc gc
  have e : T = U := V.laws.ext _ _ fun y => by
    refine ⟨fun h => ?_,fun h => ?_⟩
    · obtain ⟨i,ia,iy⟩ := tape.total _ h
      exact (ru _).mpr ⟨i,ia,iy ▸ (tape.map.2 _ ia).2⟩
    · obtain ⟨i,_,iy⟩ := (ru _).mp h
      exact (pair_domain tape.map iy).2
  have tc := e.symm ▸ uc
  exact ⟨sharp_literal_constructible_transitive V B _ _ tc tape.root,gc,tc⟩
end IU13B2.Dyadic.InternalTree.Loom
