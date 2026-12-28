import SharpMapAbsoluteness
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}
variable {G : Set V.obj}

theorem sharp_pad_prefix {U n f z : V.obj}
    (hz : V.mem z U) (hn : V.mem n V.omega) (mf : V.Map f n U) :
    ∃ r, V.Map r V.omega U ∧ sharpAssignmentAgree V n f r := by
  obtain ⟨r,h⟩ := V.relate V.omega U (push n (push z (V.env f)))
    (fun s => (V.mem (s 0) (s 2) ∧ V.atPair (s 4) (s 0) (s 1)) ∨
      (¬ V.mem (s 0) (s 2) ∧ s 1 = s 3)) (by int16410)
  change V.Rel V.omega U r (fun i y => (V.mem i n ∧ V.atPair f i y) ∨
    (¬ V.mem i n ∧ y = z)) at h
  obtain ⟨mr,_⟩ := h.map (fun i _ => by
    by_cases hi : V.mem i n
    · refine ⟨_,(mf.2 i hi).1,.inl ⟨hi,(mf.2 i hi).2⟩,?_⟩
      rintro j _ (⟨_,e⟩|⟨no,_⟩)
      · exact (map_at mf e).symm
      · exact (no hi).elim
    · refine ⟨z,hz,.inr ⟨hi,rfl⟩,?_⟩
      rintro j _ (⟨k,_⟩|⟨_,e⟩)
      · exact (hi k).elim
      · exact e)
  refine ⟨r,mr,?_⟩
  intro i y hi
  have hi' := V.omega_ord.1 n hn i hi
  constructor
  · intro e
    exact (h.2 i y hi' (pair_domain mf e).2).mpr (.inl ⟨hi,e⟩)
  · intro e
    rcases (h.2 i y hi' (pair_domain mr e).2).mp e with ⟨_,f⟩|⟨nhi,_⟩
    · exact f
    · exact (nhi hi).elim

/-- Replace an arbitrary new full assignment by an old full assignment
on every prescribed internally finite prefix. No claim that the full
new assignment was itself old. -/
theorem sharp_replace_assignment_prefix (M : Presentation O) (g : Generic O G)
    {U : V.obj} {a n : (extension M g).obj}
    (ma : (extension M g).Map a (extension M g).omega (check M g U))
    (hn : (extension M g).mem n (extension M g).omega) :
    ∃ b, V.Map b V.omega U ∧
      sharpAssignmentAgree (extension M g) n a (check M g b) := by
  let E := extension M g
  let j := check M g
  have om : E.omega = j V.omega := rfl
  obtain ⟨n₀,hn₀,rfl⟩ := ((extension_spec M g).1 _ _).mp (om ▸ hn)
  obtain ⟨r,mr,agree⟩ := sharp_assignment_prefix ma hn
  obtain ⟨P,pdef⟩ := V.cartesian V.omega U
  obtain ⟨F,_,je⟩ := sharp_old_finite_assignment M g pdef hn mr
  have oldF : V.Map F n₀ U := (sharp_original_map_iff M g F n₀ U).mpr (je.symm ▸ mr)
  obtain ⟨x,hx,_⟩ := ((extension_spec M g).1 _ _).mp (ma.2 E.empty E.laws.infinity.1.1).1
  obtain ⟨b,mb,hb⟩ := sharp_pad_prefix hx hn₀ oldF
  refine ⟨b,mb,?_⟩
  have mb' : E.Map (j b) E.omega (j U) := (sharp_original_map_iff M g b V.omega U).mp mb
  intro i y hi
  have extn : E.mem i (j n₀) := hi
  obtain ⟨i₀,hi₀,rfl⟩ := ((extension_spec M g).1 _ _).mp extn
  have fw (y : E.obj) : E.atPair r (j i₀) y ↔ E.atPair (j b) (j i₀) y := by
    by_cases hy : E.mem y (j U)
    · obtain ⟨y₀,_,rfl⟩ := ((extension_spec M g).1 _ _).mp hy
      rw [← je]
      exact ((old_edge M g F i₀ y₀).trans (hb i₀ y₀ hi₀)).trans
        (old_edge M g b i₀ y₀).symm
    · exact ⟨fun h => (hy (pair_domain mr h).2).elim,
        fun h => (hy (pair_domain mb' h).2).elim⟩
  exact (agree _ _ hi).trans (fw y)

end IU13B2.Dyadic.InternalTree.Loom
