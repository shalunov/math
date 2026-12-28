import SharpQuantifierGraph
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U a b c d x n : V.obj}

/-- Agreement on a genuinely internal finite prefix, as a pure
membership formula on set-coded assignments. -/
def sharpAssignmentAgree (V : ZFCModel.{0}) (n a b : V.obj) : Prop :=
  ∀ i y, V.mem i n → (V.atPair a i y ↔ V.atPair b i y)

theorem sharp_assignment_agree_def (V : ZFCModel.{0}) (n a b : Nat) :
    V.D (fun s => sharpAssignmentAgree V (s n) (s a) (s b)) := by
  unfold sharpAssignmentAgree
  int16410

/-- Restriction to exactly the model's finite prefix is a real
internal map. Any extension of that map gives the same pointed
prefix data, expressed as graph agreement rather than application. -/
theorem sharp_assignment_prefix (ha : V.Map a V.omega U)
    (hn : V.mem n V.omega) :
    ∃ r, V.Map r n U ∧ sharpAssignmentAgree V n a r := by
  obtain ⟨r,rel⟩ := V.relate n U (V.env a)
    (fun s => V.atPair (s 2) (s 0) (s 1)) (by int16410)
  change V.Rel n U r (fun i y => V.atPair a i y) at rel
  have iw (i : V.obj) (hi : V.mem i n) : V.mem i V.omega :=
    V.omega_ord.1 n hn i hi
  obtain ⟨rmap,_⟩ := rel.map (fun i hi =>
    ⟨_,(ha.2 i (iw i hi)).1,(ha.2 i (iw i hi)).2,
      fun y _ e => (map_at ha e).symm⟩)
  refine ⟨r,rmap,?_⟩
  intro i y hi
  have rule : V.app a i = V.app r i :=
    map_at ha ((rel.2 _ _ hi (rmap.2 _ hi).1).mp (rmap.2 _ hi).2)
  constructor
  · intro h
    exact (rule.symm.trans (map_at ha h)) ▸ (rmap.2 _ hi).2
  · intro h
    exact (rule.trans (map_at rmap h)) ▸ (ha.2 _ (iw _ hi)).2

/-- Applying the actual internal quantifier update to two assignments
that agree below n preserves agreement below n. -/
theorem sharp_prefix_push (ha : V.Map a V.omega U)
    (hc : V.Map c V.omega U) (hd : V.Map d V.omega U)
    (hn : V.mem n V.omega) (ac : sharpAssignmentPush V a c x)
    (bd : sharpAssignmentPush V b d x) (prev : sharpAssignmentAgree V n a b) :
    sharpAssignmentAgree V n c d := by
  intro i y hi
  have iw := V.omega_ord.1 n hn i hi
  have eq : V.app c i = V.app d i := by
    rcases V.pred i iw with rfl|⟨j,hj,rfl⟩
    · exact (map_at hc ac.1).trans (map_at hd bd.1).symm
    · have jn := V.omega_ord.2.1 n hn _ hi _ ((V.mem_succ _ _).mpr (.inr rfl))
      have a' := (ha.2 j hj).2
      have b' := (prev _ _ jn).mp a'
      exact (map_at hc (ac.2 _ _ _ hj rfl a')).trans (map_at hd (bd.2 _ _ _ hj rfl b')).symm
  exact ⟨fun h => (eq.symm.trans (map_at hc h)) ▸ (hd.2 _ iw).2,
    fun h => (eq.trans (map_at hd h)) ▸ (hc.2 _ iw).2⟩

end IU13B2.Dyadic.InternalTree.Loom
