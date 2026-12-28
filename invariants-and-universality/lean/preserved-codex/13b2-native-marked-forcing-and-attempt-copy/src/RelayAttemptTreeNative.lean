import RelayAmbientRankBoundNative
import RelayShortExtenderCopyTestsNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def AttemptPrefixDomain (M : ZFCModel.{0}) (e n D : M.obj) :=
  ∀ x, M.mem x D ↔ ∃ k, M.mem k n ∧ M.atPair e k x

def AttemptAtomic (M : ZFCModel.{0}) (σ D Q : M.obj) :=
  LevyGraph M σ D Q ∧ ∀ x y u v, M.atPair σ x u → M.atPair σ y v →
    (x = y ↔ u = v) ∧ (M.mem x y ↔ M.mem u v)

def ActualAttemptNode (M : ZFCModel.{0}) (w z O E J π Q P : M.obj) :=
  ∃ n p g a, P = M.ordered n a ∧ a = M.ordered p g ∧ M.mem n w ∧ M.mem z n ∧
    LevyGraph M p n w ∧ M.atPair p z z ∧
    (∀ k l i j, M.mem k l → M.atPair p k i → M.atPair p l j → M.atPair O i j) ∧
    (∀ i, (∃ k, M.atPair p k i) ↔ ∃ σ, M.atPair g i σ) ∧
    (∀ i σ τ, M.atPair g i σ → M.atPair g i τ → σ = τ) ∧
    (∀ v, M.mem v g → ∃ i σ, v = M.ordered i σ) ∧
    (∀ i σ, M.atPair g i σ →
      ∃ e D, M.atPair E i e ∧ AttemptPrefixDomain M e n D ∧ AttemptAtomic M σ D Q) ∧
    (∀ σ, M.atPair g z σ → M.sub σ π) ∧
    ∀ i j σ τ f x y u v k,
      M.atPair g i σ → M.atPair g j τ → M.atPair O i j →
      k = M.ordered i j → M.atPair J k f →
      M.atPair f x y → M.atPair σ x u → M.atPair τ y v → u = v

def ActualAttemptExtends (M : ZFCModel.{0}) (P Q : M.obj) :=
  ∃ n p g n' p' g' a a', P = M.ordered n a ∧ a = M.ordered p g ∧
    Q = M.ordered n' a' ∧ a' = M.ordered p' g' ∧ M.mem n' n ∧ M.sub p' p ∧
    ∀ i σ τ, M.atPair g' i σ → M.atPair g i τ → M.sub σ τ

/-- A code for the genuine finite-attempt stock and the strict extension
relation, using exactly the passed ambient envelope of finite maps. -/
theorem build_actual_attempt_tree
    (w z O E J π Q Bound : M.obj) :
    ∃ R μ, (∀ P, M.mem P R ↔ M.mem P Bound ∧ ActualAttemptNode M w z O E J π Q P) ∧
      (∀ U V, M.atPair μ U V ↔ M.mem U R ∧ M.mem V R ∧ ActualAttemptExtends M U V) := by
  obtain ⟨R,r⟩ := M.cut Bound (push w (push z (push O (push E (push J (push π (M.env Q)))))))
    (fun q => ActualAttemptNode M (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) (q 0)) (by
      unfold ActualAttemptNode AttemptPrefixDomain AttemptAtomic LevyGraph
      sets16410)
  change ∀ P, M.mem P R ↔ M.mem P Bound ∧ ActualAttemptNode M w z O E J π Q P at r
  obtain ⟨μ,m⟩ := M.relate R R (M.env R)
    (fun q => ActualAttemptExtends M (q 0) (q 1)) (by unfold ActualAttemptExtends; sets16410)
  refine ⟨R,μ,r,fun U V => ⟨?_,?_⟩⟩
  · intro e
    obtain ⟨a,b,u,v,eq⟩ := m.1 _ e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    exact ⟨u,v,(m.2 _ _ u v).mp e⟩
  · rintro ⟨u,v,e⟩
    exact (m.2 _ _ u v).mpr e

end IU13B2.Dyadic.InternalTree.Loom
