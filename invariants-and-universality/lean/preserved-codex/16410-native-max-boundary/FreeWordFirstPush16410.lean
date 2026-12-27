import FreeWordBoundaryCancel16410

/-! The first model-internal push of an actual finite stack run.
Before it the stack is a literal prefix of its original input stack. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option maxRecDepth 6800

namespace IU16410.FreeWord
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

def PushAt (M : ZFCModel.{0}) (opp word trace i : M.obj) : Prop :=
  ∃ w n f a, M.atPair trace i w ∧ w = M.ordered n f ∧
    M.atPair word i a ∧ ¬CanCancel M opp n f a

theorem dPushAt (M : ZFCModel.{0}) (opp word trace i : Nat) :
    M.D (fun s => PushAt M (s opp) (s word) (s trace) (s i)) := by
  unfold PushAt
  iterate 4 apply D.some
  exact (D.atPair M (trace+4) (i+4) 3).both ((D.orderedEq M 3 2 1).both
    ((D.atPair M (word+4) (i+4) 0).both (dCanCancel M (opp+4) 2 1 0).neg))

/-- Read the push test on the actual trace state and actual input letter. -/
theorem push_at_iff {A W opp word k w trace i n f : M.obj}
    (R : M.Map word k A) (P : FiniteRun M W opp word k w trace) (hi : M.mem i k)
    (state : M.app trace i = M.ordered n f) :
    PushAt M opp word trace i ↔ ¬CanCancel M opp n f (M.app word i) := by
  constructor
  · rintro ⟨u,m,g,a,pu,eu,ea,no⟩
    obtain ⟨em,eg⟩ := ordered_inj (state.symm.trans ((map_at P.map pu).trans eu))
    subst m g
    exact (map_at R ea).symm ▸ no
  · intro no
    exact ⟨_,n,f,_,(P.map.2 _ ((M.mem_succ _ _).mpr (.inl hi))).2,
      state,(R.2 _ hi).2,no⟩

/-- The least input index that pushes is internal to the model, with
the end index used if every step pops. -/
theorem first_push {opp word trace k : M.obj} (hk : M.mem k M.omega) :
    ∃ j, M.mem j (M.succ k) ∧
      (∀ i, M.mem i j → ¬PushAt M opp word trace i) ∧
      (j = k ∨ (M.mem j k ∧ PushAt M opp word trace j)) := by
  classical
  obtain ⟨V,v⟩ := M.cut k (push opp (push word (M.env trace)))
    (fun s => PushAt M (s 1) (s 2) (s 3) (s 0)) (dPushAt M 1 2 3 0)
  change ∀ i, M.mem i V ↔ M.mem i k ∧ PushAt M opp word trace i at v
  by_cases h : ∃ j, M.mem j V
  · obtain ⟨j,hj⟩ := h
    obtain ⟨i,mi,least⟩ := M.laws.foundation V (nonempty_set hj)
    obtain ⟨ik,pushI⟩ := (v _).mp mi
    exact ⟨i,(M.mem_succ _ _).mpr (.inl ik),fun s si ps =>
      least s si ((v _).mpr ⟨M.omega_ord.2.1 _ hk _ ik _ si,ps⟩),.inr ⟨ik,pushI⟩⟩
  · exact ⟨k,(M.mem_succ _ _).mpr (.inr rfl),fun i hi pi => h ⟨i,(v _).mpr ⟨hi,pi⟩⟩,.inl rfl⟩

private def LeftAt (M : ZFCModel.{0}) (trace leftWord i : M.obj) : Prop :=
  ∃ z n f, M.atPair trace i z ∧ z = M.ordered n f ∧ Prefix M f leftWord

private theorem dLeftAt (M : ZFCModel.{0}) (trace leftWord i : Nat) :
    M.D (fun s => LeftAt M (s trace) (s leftWord) (s i)) := by
  unfold LeftAt
  iterate 3 apply D.some
  exact (D.atPair M (trace+3) (i+3) 2).both
    ((D.orderedEq M 2 1 0).both (dPrefix M 0 (leftWord+3)))

private theorem zero_in_succ {n : M.obj} (hn : M.mem n M.omega) :
    M.mem M.empty (M.succ n) := by
  rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 hn with e|h|h
  · exact (M.mem_succ _ _).mpr (.inr e)
  · exact (M.mem_succ _ _).mpr (.inl h)
  · exact (M.laws.empty_spec _ h).elim

private theorem prev_mem {i n : M.obj} (hn : M.mem n M.omega)
    (h : M.mem (M.succ i) (M.succ n)) : M.mem i n := by
  have iN : M.mem i (M.succ i) := (M.mem_succ _ _).mpr (.inr rfl)
  rcases (M.mem_succ _ _).mp h with before|e
  · exact M.omega_ord.2.1 _ hn _ before _ iN
  · exact e ▸ iN

/-- Every state up to and including the first push index (or the
end) is the literal surviving prefix of the original left stack. -/
theorem popped_left_prefix {A W opp word trace k j n leftWord : M.obj}
    (char : ∀ z, M.mem z W ↔ Code M A M.omega opp z)
    (R : M.Map word k A) (hk : M.mem k M.omega)
    (P : FiniteRun M W opp word k (M.ordered n leftWord) trace)
    (hj : M.mem j (M.succ k)) (no : ∀ i, M.mem i j → ¬PushAt M opp word trace i) :
    ∀ i, M.mem i (M.succ j) → ∃ m g, M.mem m M.omega ∧ M.Map g m A ∧
      Reduced M opp g ∧ Prefix M g leftWord ∧ M.app trace i = M.ordered m g := by
  have jω := M.omega_ord.1 _ (M.laws.infinity.1.2 _ hk) _ hj
  have in_k {i : M.obj} (h : M.mem i j) : M.mem i k := by
    rcases (M.mem_succ _ _).mp hj with t|e
    · exact M.omega_ord.2.1 _ hk _ t _ h
    · exact e ▸ h
  have in_succ_k {i : M.obj} (h : M.mem i (M.succ j)) : M.mem i (M.succ k) := by
    rcases (M.mem_succ _ _).mp h with t|e
    · exact (M.mem_succ _ _).mpr (.inl (in_k t))
    · exact e.symm ▸ hj
  have all : ∀ i, M.mem i M.omega → M.mem i (M.succ j) → LeftAt M trace leftWord i := by
    refine M.induct (push trace (push leftWord (M.env (M.succ j))))
      (fun s => M.mem (s 0) (s 3) → LeftAt M (s 1) (s 2) (s 0))
      ((D.atom M 0 3).imp (dLeftAt M 1 2 0)) ?_ ?_
    · intro _
      change LeftAt M trace leftWord M.empty
      exact ⟨_,n,leftWord,P.start_eq ▸ (P.map.2 _ (zero_in_succ hk)).2,rfl,fun _ _ h => h⟩
    · intro i _ ih bound
      change M.mem (M.succ i) (M.succ j) at bound
      change LeftAt M trace leftWord (M.succ i)
      have ij := prev_mem jω bound
      have ik := in_k ij
      obtain ⟨z,m,f,pz,ez,pre⟩ := ih ((M.mem_succ _ _).mpr (.inl ij))
      have old : M.app trace i = M.ordered m f := (map_at P.map pz).trans ez
      have iNext := in_succ_k bound
      obtain ⟨v,g,eg,_,_,_⟩ := (char _).mp (P.map.2 _ iNext).1
      have st := P.step i ik
      rw [old,eg] at st
      rcases step_read.mp st with ⟨_,part,_,_,_⟩|⟨_,_,_,notCan⟩
      · exact ⟨_,v,g,eg ▸ (P.map.2 _ iNext).2,rfl,fun x a p => pre x a (part x a p)⟩
      · exact (no i ij ((push_at_iff R P ik old).mpr notCan)).elim
  intro i hi
  obtain ⟨z,m,f,pz,ez,pre⟩ := all i (M.omega_ord.1 _ (M.laws.infinity.1.2 _ jω) _ hi) hi
  obtain ⟨m',f',e,mN,F,red⟩ := (char _).mp (P.map.2 _ (in_succ_k hi)).1
  have old : M.app trace i = M.ordered m f := (map_at P.map pz).trans ez
  obtain ⟨em,ef⟩ := ordered_inj (e.symm.trans old)
  subst m' f'
  exact ⟨m,f,mN,F,red,pre,old⟩

end IU16410.FreeWord
