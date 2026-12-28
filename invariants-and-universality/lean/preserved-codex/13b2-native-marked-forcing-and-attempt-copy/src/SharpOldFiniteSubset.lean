import SharpOldPrefixReplacement
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}
variable {G : Set V.obj}

/-- Every subset of an old internally finite ordinal is an old set in
the actual original forcing extension. Characteristic graphs reduce
the claim to the checked finite-assignment theorem. -/
theorem sharp_old_finite_subset (M : Presentation O) (g : Generic O G)
    {n : V.obj} (hn : V.mem n V.omega) {A : (extension M g).obj}
    (hA : (extension M g).sub A (check M g n)) :
    ∃ B, V.sub B n ∧ check M g B = A := by
  let E := extension M g
  let j := check M g
  let Bits := V.pair V.empty V.one
  have b0 : E.mem (j V.empty) (j Bits) := (sharp_ground_membership M g _ _).mpr
    ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have b1 : E.mem (j V.one) (j Bits) := (sharp_ground_membership M g _ _).mpr
    ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  obtain ⟨f,r⟩ := E.relate (j n) (j Bits) (push A (push (j V.empty) (E.env (j V.one))))
    (fun s => (E.mem (s 0) (s 2) ∧ s 1 = s 4) ∨
      (¬ E.mem (s 0) (s 2) ∧ s 1 = s 3)) (by int16410)
  change E.Rel (j n) (j Bits) f (fun i y => (E.mem i A ∧ y = j V.one) ∨
    (¬ E.mem i A ∧ y = j V.empty)) at r
  obtain ⟨mf,_⟩ := r.map (fun i _ => by
    by_cases h : E.mem i A
    · refine ⟨j V.one,b1,.inl ⟨h,rfl⟩,?_⟩
      rintro y _ (⟨_,eq⟩|⟨no,_⟩)
      · exact eq
      · exact (no h).elim
    · refine ⟨j V.empty,b0,.inr ⟨h,rfl⟩,?_⟩
      rintro y _ (⟨yes,_⟩|⟨_,eq⟩)
      · exact (h yes).elim
      · exact eq)
  obtain ⟨P,pdef⟩ := V.cartesian V.omega Bits
  obtain ⟨F,_,fe⟩ := sharp_old_finite_assignment M g pdef
    ((sharp_ground_membership M g n V.omega).mpr hn) mf
  obtain ⟨B,b⟩ := V.cut n (push F (V.env V.one))
    (fun s => V.atPair (s 1) (s 0) (s 2)) (by int16410)
  change ∀ i, V.mem i B ↔ V.mem i n ∧ V.atPair F i V.one at b
  have eq (i : V.obj) (hi : V.mem i n) : V.mem i B ↔ E.mem (j i) A := by
    rw [b i, and_iff_right hi, ← old_edge M g F i V.one, fe]
    refine (r.2 (j i) (j V.one) ((sharp_ground_membership M g _ _).mpr hi) b1).trans ?_
    constructor
    · rintro (⟨h,_⟩|⟨_,e⟩)
      · exact h
      · exact (V.succ_ne _ ((extension_spec M g).2.1 e)).elim
    · intro h
      exact .inl ⟨h,rfl⟩
  refine ⟨B,fun i h => ((b i).mp h).1,?_⟩
  apply E.laws.ext
  intro x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := ((extension_spec M g).1 _ _).mp hx
    exact (eq i ((b i).mp hi).1).mp hi
  · intro hx
    obtain ⟨i,hi,rfl⟩ := ((extension_spec M g).1 _ _).mp (hA x hx)
    exact (sharp_ground_membership M g _ _).mpr ((eq i hi).mpr hx)

end IU13B2.Dyadic.InternalTree.Loom
