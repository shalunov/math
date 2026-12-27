import CrossRealize
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

variable {P L T D Q R a p q x y b t u : M.obj} {G : Set M.obj}

namespace Stage
variable (s : Stage M P L T D Q R a) (g : Generic (internalOrder s.it.orderOn) G)
    (A : Stock (s.world g)) (tab : DyadicTables T D a s.site (s.before g) A)

/-- The global tables must agree with these two concrete syntactic
relations on this cut. This condition makes no genericity assertion. -/
def Slice (M : ZFCModel.{0}) (Q a T D T₀ D₀ : M.obj) :=
  (∀ p v, M.mem p Q → (M.atPair T p (M.ordered a v) ↔ M.atPair T₀ p (M.ordered a v))) ∧
  ∀ p v u, M.mem p Q → (M.atPair D p (M.ordered a (M.ordered v u)) ↔
    M.atPair D₀ p (M.ordered a (M.ordered v u)))

theorem realize_slice {T₀ D₀ : M.obj} (cut : Slice M Q a T D T₀ D₀)
    (b : DyadicTables T₀ D₀ a s.site (s.before g) A) :
    DyadicTables T D a s.site (s.before g) A := by
  have perm (v) : permitted M T a (segment M G Q) v ↔ permitted M T₀ a (segment M G Q) v :=
    exists_congr fun p => and_congr_right fun hp => cut.1 p v hp.2
  refine ⟨fun v h => b.names v ((perm v).mp h),?_,?_⟩
  · intro x hx
    obtain ⟨u,h,k⟩ := b.full x hx
    exact ⟨u,(perm u).mpr h,k⟩
  · intro v u hv hu
    exact (b.compares _ _ ((perm _).mp hv) ((perm _).mp hu)).trans
      (or_congr Iff.rfl (exists_congr fun p => and_congr_right fun hp =>
        (cut.2 p v u hp.2).symm))

theorem receiver :
    ∃ N E T₀ D₀, LocalTables s.site a N E T₀ D₀ ∧
      DyadicTables T₀ D₀ a s.site (s.before g) A ∧
      (Slice M Q a T D T₀ D₀ →
        (∀ p x, M.mem p R → Prefix M p a x →
          (p ∈ segment M G R ↔ x ∈ segment M G Q ∧
            ∀ v, M.atPair p a v → (s.before g).name v ∈ s.active g A)) ∧
        ∃ z : Generic (tripleOrder A) (s.active g A),
          Generic (first (s.world g)) (firstFilter (s.world g) (s.active g A)) ∧
          Generic (successor A (factor_first z)) (secondFilter z) ∧
          joint A (factor_first z) (secondFilter z) = s.active g A) := by
  obtain ⟨N,E,T₀,D₀,l,b⟩ := dyadic_tables_at s.site a (s.before g) A
  refine ⟨N,E,T₀,D₀,l,b,?_⟩
  intro cut
  have h := s.realize_slice g A cut b
  have z := s.active_generic g A h
  exact ⟨fun _ _ hp pr => s.successor_test g A h hp pr,z,factor_first z,factor_second z,factor_eq z⟩

end Stage

end IU13B2.Dyadic.Cross
