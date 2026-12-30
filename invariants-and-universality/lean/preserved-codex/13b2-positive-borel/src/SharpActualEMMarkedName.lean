import SharpActualEMInnerStock
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B α X R β f T g x : V.obj}

/-- Eliminate named parameters using only the finitely many slots read by the formula. -/
theorem sharp_actual_em_marked_substitute {s t : Nat → V.obj} {p : Formula}
    (h : markedDefines V B t p x) (named : ∀ i, ∃ φ, markedDefines V B s φ (t i)) :
    ∃ φ, markedDefines V B s φ x := by
  choose d names using named
  let D : Nat → Formula := push (.eq 0 1) (fun i => sharpRename (push 0 (fun j => j+2)) (d i))
  have defn (y) (yc : sharpLiteralConstructible V B y) (i : Nat) :
      markedDefines V B (push y s) (D i) (push y t i) := by
    cases i with
    | zero => exact ⟨yc,fun _ _ => Iff.rfl⟩
    | succ j =>
      refine ⟨(names j).1,fun z zc => ?_⟩
      have e : push z (push y s) ∘ push 0 (fun i => i+2) = push z s := by
        funext r; cases r <;> rfl
      exact (sharp_class_rename _ _ (d j) _ _).trans (by rw [e]; exact (names j).2 _ zc)
  have step (n : Nat) (F : Formula) : ∃ ψ, ∀ y, sharpLiteralConstructible V B y →
      (sharpSat V B (push y s) ψ ↔ sharpSat V B (tabulateBefore n (push y t) (push y s)) F) := by
    induction n generalizing F with
    | zero =>
      refine ⟨F,fun y _ => ?_⟩
      have e : tabulateBefore 0 (push y t) (push y s) = push y s := by
        funext i; simp [tabulateBefore]
      rw [e]
    | succ n ih =>
      obtain ⟨ψ,hψ⟩ := ih (slotStep n (D n) F)
      refine ⟨ψ,fun y yc => ?_⟩
      have r := defn y yc n
      rw [hψ y yc,slot_truth]
      constructor
      · rintro ⟨u,uc,ds,sat⟩
        have e := (r.2 u uc).mp ds
        rw [e,slot_move] at sat
        exact sat
      · exact fun sat => ⟨_,r.1,(r.2 _ r.1).mpr rfl,by rw [slot_move]; exact sat⟩
  obtain ⟨ψ,j⟩ := step (sharpFreeBound p) p
  refine ⟨ψ,h.1,fun y yc => (j y yc).trans
    ((sharp_finite_free_vars V.mem (sharpLiteralConstructible V B) p _ (push y t) ?_).trans
      (h.2 _ yc))⟩
  intro i ib
  simp [tabulateBefore,ib]

private def emNameInputs (V : ZFCModel.{0}) (B : V.obj) (s : Nat → V.obj) (x _ : V.obj) :=
  ∃ p, markedDefines V B s p x

private theorem emStepName {n : Nat} {s : Nat → V.obj} {y : V.obj}
    (h : markedStep V B (emNameInputs V B s) n x y) :
    ∃ p, markedDefines V B s p x := by
  induction n generalizing x y with
  | zero => exact h
  | succ n ih =>
    change definedPair V B (markedStep V B (emNameInputs V B s) n) x y at h
    obtain ⟨t,u,p,tu,hp,_⟩ := h
    exact sharp_actual_em_marked_substitute hp (fun i => ih (tu i))

-- The two new slots hold an address and the ordered pair for the diagonal bit.
private def emNameDiag : Formula :=
  sharpFEx (sharpFEx (sharpFAnd (sharpBOrdered 1 2 2).compile
    (sharpFAnd (sharpBAtPair 6 1 0).compile (.mem 0 7))))

private def emNameSlots := push 1 (push 2 (push 3 (fun _ => 0)))

private def emNameRoot : Formula :=
  sharpFEx (sharpFAnd (.mem 0 2) (sharpFAnd emNameDiag (sharpRename emNameSlots rosterValue)))

private theorem emNameDiagRead (m : Marked V α X R β f B T g x) (s : Nat → V.obj)
    (sc : ∀ k, sharpLiteralConstructible V B (s k))
    (sf : s 4 = f) (sb : s 5 = B) (ia : V.mem (s 0) α) :
    sharpSat V B s emNameDiag ↔ V.app g (s 0) = x := by
  let q := V.ordered (s 0) (s 0)
  have valid : V.mem q X := (m.addresses.square.2.1 _).mpr ⟨_,_,ia,ia,rfl⟩
  have qc := sharp_marked_ordered (sc 0) (sc 0)
  have edge := m.addresses.map.2 _ valid
  have spec (j b : V.obj) (jc : sharpLiteralConstructible V B j) (bc : sharpLiteralConstructible V B b) :
      sharpSat V B (push b (push j s)) (sharpFAnd (sharpBOrdered 1 2 2).compile
        (sharpFAnd (sharpBAtPair 6 1 0).compile (.mem 0 7))) ↔
        j = q ∧ V.atPair f j b ∧ V.mem b B := by
    have c := sharp_marked_push_in (sharp_marked_push_in sc jc) bc
    rw [sharp_sat_and,sharp_sat_bounded _ _ c,sharp_bordered_sat,sharp_sat_and,
      sharp_sat_label_entry _ _ _ _ c]
    change (j = q ∧ V.atPair (s 4) j b ∧ V.mem b (s 5)) ↔ _
    rw [sf,sb]
  unfold emNameDiag
  simp only [sharp_sat_exist]
  constructor
  · rintro ⟨j,jc,b,bc,p⟩
    obtain ⟨hj,jb,bb⟩ := (spec _ _ jc bc).mp p
    subst j
    have mbit := (m.bit _ _ ia ia).mp ((map_at m.addresses.map jb).symm ▸ bb)
    exact (mbit.resolve_left (fun h => not_self h)).2
  · intro e
    have bb := (m.bit _ _ ia ia).mpr (.inr ⟨rfl,e⟩)
    have bc := sharp_literal_constructible_transitive V B _ _ (sb ▸ sc 5) bb
    exact ⟨q,qc,_,bc,(spec _ _ qc bc).mpr ⟨rfl,edge.2,bb⟩⟩

private theorem emRootRead (m : Marked V α X R β f B T g x) {E : V.obj}
    (ec : sharpLiteralConstructible V B E) (r : sharpRosterEdges V α E g) :
    markedDefines V B (push α (push E (push f (V.env B)))) emNameRoot x := by
  have ac := sharp_literal_constructible_all_ordinals V B m.addresses.square.1
  have bc := sharp_marked_own_parameter m.addresses.ord m.bounded
  have fc := sharp_marked_same_tape_address_in (Par := B) m.addresses
  refine ⟨(sharp_marked_actual_packet_in m).1,fun y yc => ?_⟩
  let s := push y (push α (push E (push f (V.env B))))
  have sc : ∀ i, sharpLiteralConstructible V B (s i) :=
    sharp_marked_push_in (sharp_marked_push_in (sharp_marked_push_in
      (sharp_marked_push_in (fun _ => bc) fc) ec) ac) yc
  have spec (i) (ic : sharpLiteralConstructible V B i) (ia : V.mem i α) :
      sharpSat V B (push i s) (sharpFAnd emNameDiag (sharpRename emNameSlots rosterValue)) ↔
        V.app g i = x ∧ y = V.app g i := by
    have env : push i s ∘ emNameSlots = push y (push α (push E (V.env i))) := by
      funext j; rcases j with _|_|_|j <;> rfl
    refine (sharp_sat_and _ _ _).trans (and_congr
      (emNameDiagRead m _ (sharp_marked_push_in sc ic) rfl rfl ia) ?_)
    exact (sharp_class_rename _ _ _ _ _).trans (by
      rw [env]; exact (rosterValue.read m r ec ia).2 _ yc)
  change sharpSat V B s (sharpFEx (sharpFAnd (.mem 0 2) _)) ↔ _
  rw [sharp_sat_exist]
  constructor
  · rintro ⟨i,ic,p⟩
    obtain ⟨ia,h⟩ := (sharp_sat_and _ _ _).mp p
    obtain ⟨ix,yi⟩ := (spec i ic ia).mp h
    exact yi.trans ix
  · intro yx
    obtain ⟨i,ia,ix⟩ := m.total _ m.root
    have ic := sharp_literal_constructible_transitive V B _ _ ac ia
    exact ⟨i,ic,(sharp_sat_and _ _ _).mpr ⟨ia,(spec i ic ia).mpr ⟨ix,yx.trans ix.symm⟩⟩⟩

/-- The actual marked root is definable from the two tape ordinals and the mark.
The distinguished roster index is recovered internally from its diagonal bit. -/
theorem sharp_actual_em_marked_name (m : Marked V α X R β f B T g x) :
    ∃ φ : Formula, ∀ y, sharpLiteralConstructible V B y →
      (sharpClassSat V.mem (sharpLiteralConstructible V B)
        (push y (push α (push β (V.env B)))) φ ↔ y = x) := by
  let s := push α (push β (V.env B))
  let Q := emNameInputs V B s
  have ac := sharp_literal_constructible_all_ordinals V B m.addresses.square.1
  have bc := sharp_literal_constructible_all_ordinals V B m.addresses.ord
  have cc := sharp_marked_own_parameter m.addresses.ord m.bounded
  have a : fixedAt V B Q 0 α := fixedAt.input ac
    (show Q α α from ⟨.eq 0 1,ac,fun _ _ => Iff.rfl⟩)
  have b : fixedAt V B Q 0 β := fixedAt.input bc
    (show Q β β from ⟨.eq 0 2,bc,fun _ _ => Iff.rfl⟩)
  have c : fixedAt V B Q 0 B := fixedAt.input cc
    (show Q B B from ⟨.eq 0 3,cc,fun _ _ => Iff.rfl⟩)
  obtain ⟨E,e,r⟩ := a.rosterEdges b c m
  obtain ⟨φ,hφ⟩ := sharp_actual_em_marked_substitute (s := s) (emRootRead m e.1 r) (by
    intro i
    rcases i with _|_|_|i
    · exact emStepName a.2
    · exact emStepName e.2
    · exact emStepName (a.address b m.addresses).2
    · exact emStepName c.2)
  exact ⟨φ,hφ.2⟩

end IU13B2.Dyadic.InternalTree.Loom
