import IU1643Fragment

namespace InvariantsUniversality.FixedMoving.Iteration
open Cardinal Order InvariantsUniversality.MissingColors
noncomputable section
open scoped Classical

open FOL IUActualGroundForcing.Membership

theorem replace (a : V) (r : V → V → Prop)
    (h : ∀ x ∈ a, ∃ y, r x y ∧ ∀ z, r x z → z = y) :
    ∃ b : V, ∀ y, y ∈ b ↔ ∃ x ∈ a, r x y := by
  let f (x : ↥a) := (h _ x.property).choose
  refine ⟨ZFSet.range f,fun y => ?_⟩
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,x.property,(h _ x.property).choose_spec.1⟩
  · rintro ⟨x,hx,hy⟩
    exact ⟨⟨x,hx⟩,((h _ hx).choose_spec.2 _ hy).symm⟩

theorem sepV (s : V) (r : V → Prop) : ∃ t : V, ∀ w, w ∈ t ↔ w ∈ s ∧ r w :=
  ⟨ZFSet.sep r s,fun _ => ZFSet.mem_sep⟩

set_option maxHeartbeats 3000000 in
theorem clauses (c : Clause) : ambient [] c.code := by
  cases c
  case pairing =>
    exact fun x y => ⟨{x,y},ZFSet.mem_pair.mpr (Or.inl rfl),ZFSet.mem_pair.mpr (Or.inr rfl),
      fun _ => ZFSet.mem_pair.mp⟩
  case unions => exact fun x => ⟨x.sUnion,fun _ => ZFSet.mem_sUnion⟩
  case power => exact fun x => ⟨x.powerset,fun _ => ZFSet.mem_powerset⟩
  case productSep =>
    exact fun x y s => sepV s fun w => ambient [w,∅,s,y,x]
      (inProduct (bound 0) (bound 1) (bound 4) 5)
  case graphs =>
    exact fun c a => replace a fun x y => ambient [y,x,a,c]
      (leastGraph (bound 0) (bound 2) (bound 3) 4)
  case values => exact fun f a => replace a fun x y => ZFSet.pair x y ∈ f
  case flipped => exact fun f a => replace a fun x z => ∃ v, ZFSet.pair x v ∈ f ∧ z = ZFSet.pair v x
  case domain => exact fun a => replace a fun e x => ∃ v, e = ZFSet.pair x v
  case certificates =>
    exact fun c o d s => sepV s fun w => ambient [w,∅,s,d,o,c]
      (certified (bound 0) (bound 1) (bound 2) (bound 5) 6)
  case sepWitness =>
    exact fun c o a b => sepV c fun w => ambient [w,∅,b,a,o,c]
      (decidesWitness (bound 0) (bound 1) (bound 2) (bound 3) (bound 5) 6)
  case sepEq =>
    exact fun c o a b => sepV c fun w => ambient [w,∅,b,a,o,c]
      (decidesEq (bound 0) (bound 1) (bound 2) (bound 3) (bound 5) 6)
  case sepTable =>
    exact fun s c o f b => sepV s fun w => ambient [w,∅,b,f,o,c,s]
      (table (bound 1) (bound 2) (bound 3) (bound 4) (bound 6) 7)

variable {D : Book} {M : Set V} {G : Set P} (g : Ground D M G)
open IUActualGroundForcing

theorem checked_fragment : IUActualGroundForcing.ModelsGround (world g) := by
  have eval (c : Clause) : c.code.eval (world g) [] :=
    (transfer g _ (l := []) (by simp [elem])).mpr (clauses c)
  have b : BaseFragment (world g) :=
    ⟨eval .pairing,eval .unions,eval .power,eval .productSep⟩
  exact fun c => (realize_iff (internal g) b _ c.closed).mpr (eval c)

theorem ground_in_extension : world g ⊆ extensionM g := by
  intro x hx
  exact (mem_extension (internal g) _ _).mpr
    ⟨_,checkName_mem (internal g) ((checked_fragment g).checkFragment (internal g)) hx,
      hereditary_checkName _ _,(val_checkName _ _ (genericM g).nonempty x).symm⟩

theorem generic_in_extension : filterSet (internal g) (filterM g) ∈ extensionM g :=
  (mem_extension (internal g) _ _).mpr
    ⟨_,genericName_mem (internal g) ((checked_fragment g).checkFragment (internal g)),
      hereditary_genericName _,(val_genericName _ _ (genericM g).nonempty).symm⟩

theorem atomic_truth {σ τ : V} (hσ : σ ∈ world g) (hτ : τ ∈ world g) :
    val (internal g) (filterM g) σ ∈ val (internal g) (filterM g) τ ↔
    ∃ p ∈ filterM g, AtomicForcesMem (internal g) p σ τ :=
  atomic_mem_iff _ ((checked_fragment g).decisionFragment (internal g)) (genericM g) hσ hτ

end
end InvariantsUniversality.FixedMoving.Iteration
