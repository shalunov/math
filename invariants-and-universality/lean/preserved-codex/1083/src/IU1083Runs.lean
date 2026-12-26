import IU1083Decide

/-! Finite computations with parameters. No sequence of external sets is
presumed to be in M. The witnesses are built by finitely many insertions. -/
noncomputable section
namespace IU1083.FO.Numbers
open IU1082 IUActualGroundForcing ZFSet Represented
variable {n : ℕ} {M x y : Z}

theorem natural (b : Basic M) (n : ℕ) : nat n ∈ M := b.trans.mem_trans (nat_omega n) b.infinity

theorem nat_lt {m n : ℕ} : nat m ∈ nat n ↔ m < n :=
  Ordinal.toZFSet_mem_toZFSet_iff.trans Nat.cast_lt

def Number (x : Z) := ∃ i, nat i = x

theorem number_def (i : Fin n) : Represented (fun _ e => Number (e i)) := by
  have l : Lookup (fun e => [e i]) 1 := by
    intro j hj
    obtain rfl : j = 0 := by omega
    exact ⟨i,fun _ => rfl⟩
  have h : Represented (fun M e => Sentences.NatOrd M (e i)) :=
    Represented.formula (Sentences.finiteOrd (Membership.bound 0) 1) (by decide) l
  refine h.change fun _ b _ he => ?_
  rw [Sentences.nat_iff b.trans (he i),omega_eq_nat_range]
  exact mem_range

theorem zero_def (i : Fin n) : Represented (fun _ e => e i = nat 0) := by
  have h : Represented (fun M e => Sentences.Empty M (e i)) := by
    unfold Sentences.Empty
    apply every
    apply no
    apply member
  exact h.change fun _ b _ he => by simpa [nat] using Sentences.empty_iff b.trans (he i)

theorem succ_def (i j : Fin n) : Represented (fun _ e => e j = insert (e i) (e i)) := by
  have h : Represented (fun M e => Sentences.Succ M (e i) (e j)) := by
    unfold Sentences.Succ
    apply every
    apply equiv
    · apply member
    apply either
    · apply equal
    · apply member
  exact h.change fun _ b _ he => Sentences.succ_iff b.trans (he i) (he j)

def Trace (M N x F : Z) (r : Z → Z → Prop) :=
  (∀ v ∈ M, pair (nat 0) v ∈ F → v = x) ∧
  ∀ i ∈ N, ∀ j ∈ M, j = insert i i → ∀ v ∈ M, pair j v ∈ F →
    ∃ u ∈ M, pair i u ∈ F ∧ r u v

def Run (M N x y : Z) (r : Z → Z → Prop) :=
  ∃ F ∈ M, pair N y ∈ F ∧ Trace M N x F r

inductive Steps (M : Z) (r : Z → Z → Prop) : ℕ → Z → Z → Prop
  | nil {x : Z} : x ∈ M → Steps M r 0 x x
  | snoc {n : ℕ} {x y z : Z} : Steps M r n x y → z ∈ M → r y z → Steps M r (n+1) x z

variable {r : Z → Z → Prop}

theorem trace_steps (b : Basic M) {N F : Z} (t : Trace M N x F r)
    (i : ℕ) (hi : nat i ⊆ N) (hy : y ∈ M) (h : pair (nat i) y ∈ F) :
    Steps M r i x y := by
  induction i generalizing y with
  | zero =>
    obtain rfl := t.1 _ hy h
    exact .nil hy
  | succ i ih =>
    have k := hi (nat_lt.mpr (Nat.lt_succ_self i))
    obtain ⟨u,hu,g,s⟩ := t.2 _ k _ (natural b _) (Sentences.succ_eq i) _ hy h
    have sub : nat i ⊆ N := by
      intro z hz
      apply hi
      rw [Sentences.succ_eq]
      exact mem_insert_of_mem _ hz
    exact .snoc (ih sub hu g) hy s

theorem singleton (b : Basic M) (h : x ∈ M) : ({x} : Z) ∈ M := by
  simpa using b.pairing _ h _ h

theorem append (b : Basic M) (hx : x ∈ M) (hy : y ∈ M) : insert x y ∈ M := by
  have e : insert x y = ({x} : Z) ∪ y := by
    ext z
    rw [mem_insert_iff,mem_union,mem_singleton]
  rw [e]
  exact b.union _ (b.pairing _ (singleton b hx) _ hy)

theorem steps_trace (b : Basic M) (h : Steps M r n x y) :
    ∃ F ∈ M, pair (nat n) y ∈ F ∧ Trace M (nat n) x F r ∧
      ∀ i v, pair (nat i) v ∈ F → i ≤ n := by
  induction h with
  | @nil x hx =>
    refine ⟨_,singleton b (b.pair (natural b 0) hx),mem_singleton.mpr rfl,⟨?_,?_⟩,?_⟩
    · intro v _ hv
      exact (pair_inj.mp (mem_singleton.mp hv)).2
    · simp [nat]
    · intro i v hv
      exact (nat_injective (pair_inj.mp (mem_singleton.mp hv)).1).le
  | @snoc n x y z prev hz s ih =>
    obtain ⟨F,hf,p,t,w⟩ := ih
    have hy := (components b.trans hf p).2
    refine ⟨_,append b (b.pair (natural b (n+1)) hz) hf,mem_insert _ _,⟨?_,?_⟩,?_⟩
    · intro v hv e
      rcases mem_insert_iff.mp e with e|e
      · exact (Nat.zero_ne_add_one _ (nat_injective (pair_inj.mp e).1)).elim
      · exact t.1 v hv e
    · intro i hi j hj ej v hv e
      rw [Sentences.succ_eq,mem_insert_iff] at hi
      rcases hi with rfl|hi
      · rw [← Sentences.succ_eq] at ej
        subst j
        rcases mem_insert_iff.mp e with e|e
        · rw [(pair_inj.mp e).2]
          exact ⟨_,hy,mem_insert_of_mem _ p,s⟩
        · exact (Nat.not_succ_le_self n (w _ _ e)).elim
      · rcases mem_insert_iff.mp e with e|e
        · have eq := (pair_inj.mp e).1
          have hk : i = nat n := by
            rw [ej,Sentences.succ_eq] at eq
            have a : i ∈ insert (nat n) (nat n) := eq ▸ mem_insert _ _
            have c : nat n ∈ insert i i := eq.symm ▸ mem_insert _ _
            rcases mem_insert_iff.mp a with ha|ha
            · exact ha
            rcases mem_insert_iff.mp c with hc|hc
            · exact hc.symm
            exact ((rank_lt_of_mem ha).asymm (rank_lt_of_mem hc)).elim
          exact (mem_irrefl _ (hk ▸ hi : nat n ∈ nat n)).elim
        obtain ⟨u,hu,k,l⟩ := t.2 i hi j hj ej v hv e
        exact ⟨_,hu,mem_insert_of_mem _ k,l⟩
    · intro i v e
      rcases mem_insert_iff.mp e with e|e
      · exact (nat_injective (pair_inj.mp e).1).le
      · exact (w _ _ e).trans (Nat.le_succ _)

theorem run_iff (b : Basic M) (hy : y ∈ M) :
    Run M (nat n) x y r ↔ Steps M r n x y := by
  constructor
  · rintro ⟨_,_,h,t⟩
    exact trace_steps b t n (fun _ hu => hu) hy h
  · intro h
    obtain ⟨F,hf,p,t,_⟩ := steps_trace b h
    exact ⟨F,hf,p,t⟩

theorem run_def (i x y : Fin n) (p : Z → Env n → Z → Z → Prop)
    (h : ∀ {m : ℕ} (f : Fin n → Fin m) (j k : Fin m),
      Represented (fun M e => p M (e ∘ f) (e j) (e k))) :
    Represented (fun M e => Run M (e i) (e x) (e y) (p M e)) := by
  unfold Run Trace
  apply Represented.some
  apply both
  · apply pairMem
  apply both
  · apply every
    apply arr
    · have hp : Represented (fun M (e : Env (n+2)) =>
          ∃ a ∈ M, a = nat 0 ∧ pair a (e 0) ∈ e (Fin.succ 0)) := by
        apply Represented.some
        apply both
        · apply zero_def
        · apply pairMem
      exact hp.change fun _ b _ _ =>
        ⟨fun ⟨_,_,rfl,t⟩ => t,fun t => ⟨_,natural b 0,rfl,t⟩⟩
    apply equal
  apply allIn
  apply every
  apply arr
  · apply succ_def
  apply every
  apply arr
  · apply pairMem
  apply Represented.some
  apply both
  · apply pairMem
  exact h (fun i => i.succ.succ.succ.succ.succ) 0 1

end IU1083.FO.Numbers
