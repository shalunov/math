import Transfer16411

/-! Internal cardinal obstruction to first countability of the actual
power, in the same model as the host. No external functions are used. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU16411.Top
open IU16410 ZFCModel
universe u
variable {M : ZFCModel.{u}} {H P : GroupCode M} {t T : M.obj}

/-- Even a nonstandard model must see a second point in an exact-weight host. -/
theorem second_point (top : GroupTopology H t) (w : WeightEq H t M.K) :
    ∃ a, M.mem a H.carrier ∧ a ≠ H.id := by
  by_contra no
  have trivial (x) (hx : M.mem x H.carrier) : x = H.id :=
    Classical.byContradiction fun ne => no ⟨x,hx,ne⟩
  apply w.2 M.omega M.omega_card (omega_lt_K M)
  obtain ⟨R,hR⟩ := M.relate H.carrier M.omega (M.env H.id)
    (fun s => s 0 = s 2) (by sets16410)
  refine ⟨R,?_⟩
  intro U hu x hx h
  have zero := M.laws.infinity.1.1
  refine ⟨_,H.carrier,zero,top.univ,hx,?_,?_⟩
  · intro y hy
    exact (show x = y from (trivial x hx).trans (trivial y hy).symm) ▸ h
  · exact fun y => ⟨fun hy => (hR.2 y _ hy zero).mpr (trivial y hy),
      fun hy => (rdom hR hy).1⟩

/-- Code every internal subset of K by a point of the internal power.
The two letters of its characteristic function are the unit and a
second point of the original group. -/
theorem boolean_cube (p : Power H P t T) {a : M.obj}
    (ha : M.mem a H.carrier) (ne : a ≠ H.id) :
    M.AtMost (M.power M.K) P.carrier := by
  obtain ⟨R,hR⟩ := M.relate (M.power M.K) P.carrier (M.env a)
    (fun s => ∀ i, M.mem i (s 0) ↔ M.atPair (s 1) i (s 2)) (by sets16410)
  change M.Rel (M.power M.K) P.carrier R
    (fun U f => ∀ i, M.mem i U ↔ M.atPair f i a) at hR
  apply disjoint_codes hR
  · intro U hu
    obtain ⟨r,hr⟩ := M.relate M.K H.carrier (push U (M.env a))
      (fun s => M.mem (s 0) (s 2) ↔ s 1 = s 3) (by sets16410)
    change M.Rel M.K H.carrier r (fun i x => M.mem i U ↔ x = a) at hr
    have tot (i) (_hi : M.mem i M.K) : ∃ x, M.mem x H.carrier ∧ (M.mem i U ↔ x = a) := by
      by_cases hi : M.mem i U
      · exact ⟨a,ha,iff_of_true hi rfl⟩
      · exact ⟨H.id,H.unit_mem,iff_of_false hi (Ne.symm ne)⟩
    obtain ⟨f,hf,v⟩ := ZFCModel.select hr tot
    refine ⟨f,(p.carrier _).mpr hf,?_⟩
    intro i
    constructor
    · intro hi
      have h := (M.laws.power_spec _ _).mp hu i hi
      rw [← (v i h).mp hi]
      exact (hf.2 _ h).2
    · intro h
      exact (v _ (pair_domain hf h).1).mpr (map_at hf h)
  · intro U V f _ _ _ u v
    exact M.laws.ext _ _ fun i => (u i).trans (v i).symm

theorem large_power (p : Power H P t T) (top : GroupTopology H t) (w : WeightEq H t M.K) :
    M.AtMost (M.power M.K) P.carrier ∧ ¬ M.AtMost P.carrier M.K := by
  obtain ⟨a,ha,ne⟩ := second_point top w
  have h := boolean_cube p ha ne
  exact ⟨h,fun k => M.cantor M.K (ZFCModel.trans h k)⟩

/-- In particular the topological power used by the initial diagonal
is genuinely nonmetrizable, even internally. -/
theorem power_nonmetric (p : Power H P t T) (top : GroupTopology H t)
    (w : WeightEq H t M.K) (seq : M.CountablePower M.K) :
    ¬ MetrizableSIN P T :=
  fun met => (large_power p top w).2 (metrizable_closed_size met p.weight.1 seq)

end IU16411.Top
