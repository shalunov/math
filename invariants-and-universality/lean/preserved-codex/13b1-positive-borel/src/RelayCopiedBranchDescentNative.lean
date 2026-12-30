import RelayInclusionCopyUnrankedNative
import RelayAmbientRankBoundNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 23000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V M : ZFCModel.{0}}

/-- Exactly the four tree inputs r, m, sm and b of
actual_attempt_branch_elementary_limit, all back in V. -/
def OriginalAttemptBranch (V : ZFCModel.{0}) (O E J π Q : V.obj) :=
  ∃ R μ S,
    (∀ x, V.mem x R → ActualAttemptNode V V.omega V.empty O E J π Q x) ∧
    (∀ x y, V.mem x R → V.mem y R → (V.atPair μ x y ↔ ActualAttemptExtends V x y)) ∧
    V.Map S V.omega R ∧
    ∀ k, V.mem k V.omega → V.atPair μ (V.app S (V.succ k)) (V.app S k)

/-- Return an actual V-coded branch. S is only needed in M and is not
identified with the sequence selected in V. -/
theorem actual_copied_branch_descent {L O E J π Q A : V.obj} {T ν S : M.obj}
    (e : Inclusion V M)
    (em : ∀ i, V.mem i V.omega → ∃ q, V.atPair E i q ∧ V.Map q V.omega (V.app L i))
    (ef : ∀ i a b, V.atPair E i a → V.atPair E i b → a = b)
    (edom : ∀ i a, V.atPair E i a → V.mem i V.omega)
    (bd : ∀ i, V.mem i V.omega → V.sub (V.app L i) A)
    (t : ∀ x, M.mem x T → ActualAttemptNode M M.omega M.empty (e.j O) (e.j E) (e.j J) (e.j π) (e.j Q) x)
    (u : ∀ x y, M.mem x T → M.mem y T → M.atPair ν x y → ActualAttemptExtends M x y)
    (sm : M.Map S M.omega T)
    (branch : ∀ k, M.mem k M.omega → M.atPair ν (M.app S (M.succ k)) (M.app S k)) :
    OriginalAttemptBranch V O E J π Q := by
  have enums i q k x (iq : V.atPair E i q) (kx : V.atPair q k x) : V.mem x A := by
    have iw := edom _ _ iq
    obtain ⟨a,ia,am⟩ := em _ iw
    obtain rfl := ef _ _ _ iq ia
    exact bd _ iw _ (pair_domain am kx).2
  obtain ⟨R,μ,r,m⟩ := complete_actual_attempt_tree (O := O) (J := J) (π := π) (Q := Q) enums
  obtain ⟨sm',br'⟩ := actual_inclusion_branch_on_original_tree e em ef bd r m t u sm branch
  have yes : ∃ s, V.Map s V.omega R ∧
      ∀ k, V.mem k V.omega → V.atPair μ (V.app s (V.succ k)) (V.app s k) := by
    by_contra no
    exact actual_inclusion_branch_excludes_rank e sm' br' (ranked_attempt_tree no)
  obtain ⟨s,ms,b⟩ := yes
  exact ⟨R,μ,s,fun _ h => (r _).mp h,fun _ _ xx yy =>
    ⟨fun h => ((m _ _).mp h).2.2,fun h => (m _ _).mpr ⟨xx,yy,h⟩⟩,ms,b⟩

theorem actual_shared_copied_branch_descent {L O E J π Q A U : V.obj}
    (e : Inclusion V M)
    (em : ∀ i, V.mem i V.omega → ∃ q, V.atPair E i q ∧ V.Map q V.omega (V.app L i))
    (ef : ∀ i a b, V.atPair E i a → V.atPair E i b → a = b)
    (edom : ∀ i a, V.atPair E i a → V.mem i V.omega)
    (bd : ∀ i, V.mem i V.omega → V.sub (V.app L i) A)
    (copy : SharedCopiedBranch M (e.j L) (e.j O) (e.j J) (e.j E) (e.j π) (e.j Q) (e.j U)) :
    OriginalAttemptBranch V O E J π Q := by
  obtain ⟨P,C,W,L',J',T,ν,S,w,_⟩ := copy
  obtain ⟨_,_,_,_,_,_,_,sm,b,t,u⟩ := w
  exact actual_copied_branch_descent e em ef edom bd t
    (fun _ _ xx yy => (u _ _ xx yy).mp) sm b

/-- The only local copying obligation here is in M, possibly a larger
model. It yields both the elementary chart roster there and a branch
available to the original V receiver. -/
theorem actual_original_branch_from_included_lifts {L O E J F π Q A U : V.obj}
    (e : Inclusion V M)
    (orig : OriginalTreeDiagram V L O J F)
    (forward : ∀ i j, V.atPair O i j → V.mem i j)
    (trans : ∀ i j k, V.atPair O i j → V.atPair O j k → V.atPair O i k)
    (lm : V.Map L V.omega U)
    (em : ∀ i, V.mem i V.omega → ∃ q, V.atPair E i q ∧ V.Map q V.omega (V.app L i))
    (ef : ∀ i a b, V.atPair E i a → V.atPair E i b → a = b)
    (edom : ∀ i a, V.atPair E i a → V.mem i V.omega)
    (bd : ∀ i, V.mem i V.omega → V.sub (V.app L i) A)
    (root : Elementary V (V.app L V.empty) Q π)
    (lift : LocalCopyLifts M (e.j L) (e.j O) (e.j J) (e.j π) (e.j Q)) :
    SharedCopiedBranch M (e.j L) (e.j O) (e.j J) (e.j E) (e.j π) (e.j Q) (e.j U) ∧
    OriginalAttemptBranch V O E J π Q := by
  obtain ⟨tree,fw,tr,levels',enums,uniq,domain,sub⟩ :=
    actual_inclusion_copy_inputs e orig forward trans lm em ef edom bd
  have base : Elementary M (M.app (e.j L) M.empty) (e.j Q) (e.j π) := by
    rw [← e.zero,lift_app e lm V.laws.infinity.1.1]
    exact actual_inclusion_elementary e root
  have copy := actual_shared_copied_branch_from_lifts tree fw tr levels' enums uniq domain sub base lift
  exact ⟨copy,actual_shared_copied_branch_descent e em ef edom bd copy⟩

end IU13B2.Dyadic.InternalTree.Loom
