import FreeWordReducedPrefix16410

/-! Shift and restrict an existing finite trace, then use the literal
reduced prefix to run the very same normalizer from an arbitrary
actual reduced stack. No reconstruction of the stack recursion. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7300000
set_option maxRecDepth 6000

namespace IU16410.FreeWord
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

private theorem zero_in_succ {n : M.obj} (hn : M.mem n M.omega) :
    M.mem M.empty (M.succ n) := by
  rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 hn with e|h|h
  · exact (M.mem_succ _ _).mpr (.inr e)
  · exact (M.mem_succ _ _).mpr (.inl h)
  · exact (M.laws.empty_spec _ h).elim

private theorem succ_in_succ {i n : M.obj} (hn : M.mem n M.omega) (hi : M.mem i n) :
    M.mem (M.succ i) (M.succ n) := by
  have h := M.laws.infinity.1.2 _ (M.omega_ord.1 _ hn _ hi)
  rcases M.omega_ord.2.2 _ _ h hn with e|e|e
  · exact (M.mem_succ _ _).mpr (.inr e)
  · exact (M.mem_succ _ _).mpr (.inl e)
  · rcases (M.mem_succ _ _).mp e with j|j
    · exact (not_self M _ (M.omega_ord.2.1 _ hn _ hi _ j)).elim
    · exact (not_self M _ (j ▸ hi)).elim

/-- The suffix is an actual restriction of the original trace along
the original offset; the endpoint and every indexed state are exact. -/
theorem slice_finite_run {A W opp n k f l r input w p : M.obj}
    (hk : M.mem k M.omega) (off : NatOffset M n f)
    (J : JoinedMap M A n k f l r input) (P : FiniteRun M W opp input (M.app f k) w p) :
    ∃ v, FiniteRun M W opp r k (M.app p n) v ∧
      ∀ j, M.mem j (M.succ k) → M.app v j = M.app p (M.app f j) := by
  obtain ⟨v,V,read⟩ := shift_restrict_map off (M.laws.infinity.1.2 _ hk) (off.step k hk) P.map
  refine ⟨v,⟨V,(read _ (zero_in_succ hk)).trans (congrArg (M.app p) off.start),?_⟩,read⟩
  intro j jk
  have jω := M.omega_ord.1 _ hk _ jk
  have old := P.step _ ((nat_offset_order off jω hk).mp jk)
  rw [J.right _ jk] at old
  rw [read _ ((M.mem_succ _ _).mpr (.inl jk)),read _ (succ_in_succ hk jk),off.step j jω]
  exact old

/-- Readback for a word with a reduced prefix. The result is an actual
suffix run started at that prefix, with the same final state as the
unmodified whole-word normalizer. -/
theorem suffix_run_from_reduced_prefix {A W opp n k f l r input u : M.obj}
    (char : ∀ z, M.mem z W ↔ Code M A M.omega opp z)
    (hn : M.mem n M.omega) (hk : M.mem k M.omega) (off : NatOffset M n f)
    (L : M.Map l n A) (J : JoinedMap M A n k f l r input)
    (red : Reduced M opp l) (U : NormalScan M W opp input (M.app f k) u) :
    ∃ p, FiniteRun M W opp r k (M.ordered n l) p ∧
      M.app p k = M.app u (M.app f k) := by
  have mout := (off.map.2 _ hk).1
  have included : M.sub n (M.app f k) :=
    fun i hi => (nat_offset_partition off hk i).mpr (.inl hi)
  have normal := original_reduced_prefix char J.map L mout hn included J.left red U
  obtain ⟨p,P,readP⟩ := U.to_finite J.map mout
  obtain ⟨v,V,readV⟩ := slice_finite_run hk off J P
  have nb := (nat_offset_order off M.laws.infinity.1.1 (M.laws.infinity.1.2 _ hk)).mp
    (zero_in_succ hk)
  rw [off.start,off.step k hk] at nb
  have st : M.app p n = M.ordered n l := (readP n nb).trans normal
  refine ⟨v,st ▸ V,?_⟩
  exact (readV k ((M.mem_succ _ _).mpr (.inr rfl))).trans
    (readP _ ((M.mem_succ _ _).mpr (.inr rfl)))

/-- Every originally coded reduced initial stack supports a literal
finite run of every model-finite input. This is obtained by truncating
a whole-word normalizer, not by postulating an arbitrary-start law. -/
theorem finite_run_from_stack {A W opp r k start : M.obj}
    (char : ∀ z, M.mem z W ↔ Code M A M.omega opp z)
    (S : Code M A M.omega opp start) (R : M.Map r k A) (hk : M.mem k M.omega) :
    ∃ p, FiniteRun M W opp r k start p ∧ Code M A M.omega opp (M.app p k) := by
  obtain ⟨n,l,rfl,hn,L,red⟩ := S
  obtain ⟨f,off⟩ := nat_offset_exists hn
  obtain ⟨input,J⟩ := join_maps off hk L R
  obtain ⟨u,U,out⟩ := normalize char J.map (off.map.2 _ hk).1
  obtain ⟨p,P,last⟩ := suffix_run_from_reduced_prefix char hn hk off L J red U
  exact ⟨p,P,last.symm ▸ out⟩

end IU16410.FreeWord
