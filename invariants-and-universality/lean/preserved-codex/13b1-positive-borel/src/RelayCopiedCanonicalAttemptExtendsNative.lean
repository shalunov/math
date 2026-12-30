import RelayAttemptCanonicalNodeNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

namespace IU13B2.Dyadic.InternalTree.Loom

variable {M : ZFCModel.{0}}

/-- Enlarging the prefix and commuting through the copied diagram extends
the literal canonical row, not just its values at externally standard indices. -/
theorem actual_copied_canonical_row_sub {n₀ n₁ e f₀ f₁ c₀ c₁ σ₀ σ₁ A B₀ B₁ Q₀ Q₁ : M.obj}
    (inc : M.sub n₀ n₁)
    (em : M.Map e M.omega A)
    (f0 : M.Map f₀ A B₀) (f1 : M.Map f₁ A B₁)
    (c0 : M.Map c₀ B₀ Q₀) (c1 : M.Map c₁ B₁ Q₁)
    (comm : ∀ x, M.mem x A → M.app c₀ (M.app f₀ x) = M.app c₁ (M.app f₁ x))
    (read0 : ∀ x y, M.atPair σ₀ x y ↔ AttemptCanonicalRead M n₀ e f₀ c₀ x y)
    (read1 : ∀ x y, M.atPair σ₁ x y ↔ AttemptCanonicalRead M n₁ e f₁ c₁ x y)
    (pair0 : ∀ z, M.mem z σ₀ → ∃ x y, z = M.ordered x y) :
    M.sub σ₀ σ₁ := by
  intro z zz
  obtain ⟨x,y,rfl⟩ := pair0 _ zz
  obtain ⟨⟨i,in0,ix⟩,u,xu,uy⟩ := (read0 _ _).mp zz
  have xA := (pair_domain em ix).2
  have f1x := f1.2 _ xA
  have oldRead : M.app c₀ (M.app f₀ x) = y :=
    (congrArg (M.app c₀) (map_at f0 xu)).trans (map_at c0 uy)
  have newRead : M.app c₁ (M.app f₁ x) = y := (comm _ xA).symm.trans oldRead
  exact (read1 _ _).mpr ⟨⟨i,inc _ in0,ix⟩,_,f1x.2,newRead ▸ (c1.2 _ f1x.1).2⟩

/-- The original copied extension uses entries from the actual source
enumeration; the copy-square conditions are on that very stage, not a
different elementary copy chart. -/
theorem actual_copied_canonical_nodes_extend
    {n₀ n₁ p₀ p₁ g₀ g₁ : M.obj}
    (grow : M.mem n₀ n₁) (path : M.sub p₀ p₁)
    (rows : ∀ i σ₀ σ₁, M.atPair g₀ i σ₀ → M.atPair g₁ i σ₁ →
      ∃ e f₀ f₁ c₀ c₁ A B₀ B₁ Q₀ Q₁, M.Map e M.omega A ∧
        M.Map f₀ A B₀ ∧ M.Map f₁ A B₁ ∧ M.Map c₀ B₀ Q₀ ∧ M.Map c₁ B₁ Q₁ ∧
        (∀ x, M.mem x A → M.app c₀ (M.app f₀ x) = M.app c₁ (M.app f₁ x)) ∧
        (∀ x y, M.atPair σ₀ x y ↔ AttemptCanonicalRead M n₀ e f₀ c₀ x y) ∧
        (∀ x y, M.atPair σ₁ x y ↔ AttemptCanonicalRead M n₁ e f₁ c₁ x y) ∧
        (∀ z, M.mem z σ₀ → ∃ x y, z = M.ordered x y))
    (ord : M.Ordinal n₁) :
    ActualAttemptExtends M (M.ordered n₁ (M.ordered p₁ g₁))
      (M.ordered n₀ (M.ordered p₀ g₀)) := by
  refine ⟨n₁,p₁,g₁,n₀,p₀,g₀,_,_,rfl,rfl,rfl,rfl,grow,path,?_⟩
  intro i s t is it
  obtain ⟨e,f,g,c,d,A,B,C,Q,R,em,fm,gm,cm,dm,square,sr,tr,pair⟩ := rows _ _ _ is it
  exact actual_copied_canonical_row_sub (ord.1 _ grow) em fm gm cm dm square sr tr pair

end IU13B2.Dyadic.InternalTree.Loom
