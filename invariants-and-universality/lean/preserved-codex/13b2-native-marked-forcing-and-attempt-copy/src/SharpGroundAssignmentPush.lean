import SharpCrossPrefixQuantifier
import SharpLiteralMaskCheck
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}
variable {G : Set V.obj}

theorem sharp_old_edge_target (M : Presentation O) (g : Generic O G) (X p : V.obj)
    (x : (extension M g).obj) (h : (extension M g).atPair (check M g X) (check M g p) x) :
    ∃ q, V.atPair X p q ∧ check M g q = x := by
    let E := extension M g
    let j := check M g
    obtain ⟨b,hb,e⟩ := ((extension_spec M g).1 _ _).mp h
    -- An arbitrary old object need not be a pair, but each member of
    -- its displayed pair image is old, including the set containing x.
    change j b = E.ordered (j p) x at e
    have sep : E.mem (E.pair (j p) x) (j b) := by
      rw [e]
      exact (E.laws.pair_spec _ _ _).mpr (.inr rfl)
    obtain ⟨d,hd,de⟩ := ((extension_spec M g).1 _ _).mp sep
    change j d = E.pair (j p) x at de
    have xm : E.mem x (j d) := by
      rw [de]
      exact (E.laws.pair_spec _ _ _).mpr (.inr rfl)
    obtain ⟨y,_,rfl⟩ := ((extension_spec M g).1 _ _).mp xm
    exact ⟨y,(old_edge M g _ _ _).mp h,rfl⟩

theorem sharp_ground_push_iff (M : Presentation O) (g : Generic O G) (a b x : V.obj) :
    sharpAssignmentPush (extension M g) (check M g a) (check M g b) (check M g x) ↔
      sharpAssignmentPush V a b x := by
  let E := extension M g
  let j := check M g
  have om : E.omega = j V.omega := rfl
  have em : E.empty = j V.empty := rfl
  have sec (z : V.obj) : j (V.succ z) = E.succ (j z) := by
    simp only [Sets.succ,Sets.singleton,j,E,sharp_ground_union M g,sharp_ground_pair M g]
    rfl
  unfold sharpAssignmentPush
  apply and_congr
  · change E.atPair (j b) E.empty (j x) ↔ _
    rw [em]
    exact old_edge M g _ _ _
  · constructor
    · intro h n m y hn e aS
      subst m
      have nE : E.mem (j n) E.omega := by
        rw [om]
        exact (sharp_ground_membership M g _ _).mpr hn
      exact (old_edge M g _ _ _).mp
        (h (j n) (j (V.succ n)) (j y) nE (sec n) ((old_edge M g _ _ _).mpr aS))
    · intro h n m y hn eq ae
      have hN : E.mem n (j V.omega) := by rw [← om]; exact hn
      obtain ⟨n₀,hn₀,rfl⟩ := ((extension_spec M g).1 _ _).mp hN
      subst m
      obtain ⟨y₀,hy₀,rfl⟩ := sharp_old_edge_target M g a n₀ y ae
      rw [← sec]
      exact (old_edge M g _ _ _).mpr (h n₀ (V.succ n₀) y₀ hn₀ rfl hy₀)

/-- The authentic old assignment carrier embedded into the extension is
closed under every internal quantifier value of the old interpreted U. -/
theorem sharp_ground_assignment_closed (M : Presentation O) (g : Generic O G)
    {U A : V.obj} (env : ∀ a, V.mem a A ↔ V.Map a V.omega U) :
    let E := extension M g
    let j := check M g
    (∀ a, E.mem a (j A) → E.Map a E.omega (j U)) ∧
    ∀ a z, E.mem a (j A) → E.mem z (j U) → ∃ b, E.mem b (j A) ∧ sharpAssignmentPush E a b z := by
  intro E j
  constructor
  · intro a ha
    obtain ⟨a₀,ha₀,rfl⟩ := ((extension_spec M g).1 _ _).mp ha
    exact (sharp_original_map_iff M g _ _ _).mp ((env a₀).mp ha₀)
  · intro a z ha hz
    obtain ⟨a₀,ha₀,rfl⟩ := ((extension_spec M g).1 _ _).mp ha
    obtain ⟨z₀,hz₀,rfl⟩ := ((extension_spec M g).1 _ _).mp hz
    obtain ⟨b,mb,push⟩ := sharp_assignment_push_exists hz₀ ((env a₀).mp ha₀)
    exact ⟨j b,(sharp_ground_membership M g _ _).mpr ((env b).mpr mb),
      (sharp_ground_push_iff M g _ _ _).mpr push⟩

end IU13B2.Dyadic.InternalTree.Loom
