import IU821Branch

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.JPCube (Cantor fairHaar)
open Context
variable {M : Z}

/-- A finite record of the sequence, stored as a graph, not a choice
of an infinite sequence in the model. -/
def traceCode (p : ℕ → Z) (n : ℕ) : Z :=
  ZFSet.range fun i : Fin n => pair (nat i.val) (p i.val)

theorem trace_digit {p : ℕ → Z} {n i : ℕ} {b : Z} :
    pair (nat i) b ∈ traceCode p n ↔ i < n ∧ p i = b := by
  rw [traceCode,mem_range]
  constructor
  · rintro ⟨⟨j,hj⟩,e⟩
    obtain ⟨u,v⟩ := pair_injective e
    change nat j = nat i at u
    obtain rfl := nat_injective u
    exact ⟨hj,v⟩
  · exact fun h => ⟨⟨i,h.1⟩,congrArg (pair _) h.2⟩

theorem trace_mem (z : ZFModel M) {p : ℕ → Z} (hp : ∀ i, p i ∈ M) (n : ℕ) :
    traceCode p n ∈ M := by
  induction n with
  | zero =>
    have e : traceCode p 0 = ∅ := by
      apply ZFSet.ext
      simp [traceCode]
    exact e.symm ▸ z.empty
  | succ n ih =>
    have e : traceCode p (n+1) = insert (pair (nat n) (p n)) (traceCode p n) := by
      apply ZFSet.ext
      intro w
      rw [mem_insert_iff]
      constructor
      · intro h
        obtain ⟨i,rfl⟩ := mem_range.mp h
        rcases Nat.lt_succ_iff_lt_or_eq.mp i.isLt with l|r
        · exact Or.inr (trace_digit.mpr ⟨l,rfl⟩)
        · exact Or.inl (congrArg (fun k => pair (nat k) (p k)) r)
      · rintro (rfl|h)
        · exact trace_digit.mpr ⟨n.lt_succ_self,rfl⟩
        obtain ⟨i,rfl⟩ := mem_range.mp h
        exact trace_digit.mpr ⟨i.isLt.trans n.lt_succ_self,rfl⟩
    rw [e,ZFSet.insert_eq]
    exact z.ground.union (z.ground.singleton (z.ground.pair (z.nat_mem _) (hp _))) ih

theorem listCode_mem (z : ZFModel M) (w : List ℕ) : listCode w ∈ M := by
  let f (i : ℕ) := nat (w[i]?.getD 0)
  have e : listCode w = traceCode f w.length := by
    unfold listCode traceCode
    congr 1
    funext i
    simp [f]
  rw [e]
  exact trace_mem z (fun _ => z.nat_mem _) _

def suc (M x y : Z) : Prop := ∀ u ∈ M, u ∈ y ↔ u ∈ x ∨ u = x

theorem suc_iff (z : ZFModel M) {x y : Z} (hx : x ∈ M) (hy : y ∈ M) :
    suc M x y ↔ y = insert x x := by
  constructor
  · intro h
    apply ZFSet.ext
    intro u
    rw [mem_insert_iff,or_comm]
    by_cases hu : u ∈ M
    · exact h _ hu
    · constructor
      · exact fun a => (hu (z.down hy a)).elim
      · rintro (a|rfl)
        · exact (hu (z.down hx a)).elim
        · exact (hu hx).elim
  · intro e u _
    rw [e,mem_insert_iff,or_comm]

theorem nat_suc (i : ℕ) : nat (i+1) = insert (nat i) (nat i) := by
  simp [nat,Ordinal.toZFSet_add_one]

theorem succFormula {C : Context M} {X Y : C.Space → Z}
    (x : C.Reads X) (y : C.Reads Y) : C.Expresses (fun a => suc M (X a) (Y a)) := by
  unfold suc
  apply allIn
  exact (C.here.mem y.lift).iff ((C.here.mem x.lift).disj (C.here.eq x.lift))

def iteration (M : Z) (S : Z → Z → Z → Prop) (a start n y : Z) : Prop :=
  ∃ f ∈ M, pair (nat 0) start ∈ f ∧
    (∀ t ∈ M, pair (nat 0) t ∈ f → t = start) ∧
    (∀ i ∈ n, ∀ j ∈ M, suc M i j → ∀ t ∈ M, pair i t ∈ f →
      ∀ u ∈ M, pair j u ∈ f ↔ S a t u) ∧ pair n y ∈ f

theorem in_nat {i : Z} {n : ℕ} (h : i ∈ nat n) : ∃ k < n, i = nat k := by
  induction n with
  | zero => simp [nat] at h
  | succ n ih =>
    rw [nat_suc,mem_insert_iff] at h
    rcases h with rfl|a
    · exact ⟨n,n.lt_succ_self,rfl⟩
    obtain ⟨k,l,rfl⟩ := ih a
    exact ⟨k,l.trans n.lt_succ_self,rfl⟩

theorem iteration_iff (z : ZFModel M) {S : Z → Z → Z → Prop} {a y : Z}
    {p : ℕ → Z} (hp : ∀ i, p i ∈ M)
    (step : ∀ i, ∀ u ∈ M, S a (p i) u ↔ p (i+1) = u) (n : ℕ) (hy : y ∈ M) :
    iteration M S a (p 0) (nat n) y ↔ p n = y := by
  constructor
  · rintro ⟨f,_,e,unique,run,out⟩
    have aux (k : ℕ) (le : k ≤ n) : ∀ v ∈ M, pair (nat k) v ∈ f ↔ p k = v := by
      induction k with
      | zero =>
        intro v hv
        exact ⟨fun h => (unique v hv h).symm,fun h => h ▸ e⟩
      | succ k ih =>
        have prev := (ih (Nat.le_of_succ_le le) _ (hp k)).mpr rfl
        exact fun v hv => (run _ (nat_nat.mpr le) _ (z.nat_mem _)
          ((suc_iff z (z.nat_mem k) (z.nat_mem _)).mpr (nat_suc k)) _
          (hp k) prev v hv).trans (step k v hv)
    exact (aux n le_rfl _ hy).mp out
  · rintro rfl
    refine ⟨_,trace_mem z hp (n+1),trace_digit.mpr ⟨Nat.zero_lt_succ _,rfl⟩,
      fun _ _ h => (trace_digit.mp h).2.symm,?_,trace_digit.mpr ⟨n.lt_succ_self,rfl⟩⟩
    intro i hi j hj e t _ ht u hu
    obtain ⟨k,hk,rfl⟩ := in_nat hi
    have eq := (suc_iff z (z.nat_mem _) hj).mp e
    rw [← nat_suc] at eq
    rw [eq,trace_digit,← (trace_digit.mp ht).2,step _ u hu,and_iff_right (Nat.succ_lt_succ hk)]

def Arith (M : Z) (S : Z → Z → Z → Prop) : Prop :=
  ∀ {C : Context M} {A B D : C.Space → Z}, C.Reads A → C.Reads B → C.Reads D →
    C.Reads (fun _ => nat 0) → C.Expresses (fun i => S (A i) (B i) (D i))

theorem iterationFormula (z : ZFModel M) {S : Z → Z → Z → Prop} (s : Arith M S)
    {C : Context M} {A B N Y : C.Space → Z} (a : C.Reads A) (b : C.Reads B)
    (n : C.Reads N) (y : C.Reads Y) (o : C.Reads (fun _ => nat 0)) :
    C.Expresses (fun i => iteration M S (A i) (B i) (N i) (Y i)) := by
  unfold iteration
  apply existsIn
  apply Expresses.conj ((o.lift.opair b.lift z).mem C.here)
  apply Expresses.conj
  · apply allIn
    exact ((o.lift.lift.opair C.more.here z).mem C.here.lift).imp (C.more.here.eq b.lift.lift)
  apply Expresses.conj
  · apply ball z n.lift
    apply allIn
    apply Expresses.imp (succFormula C.more.here.lift C.more.more.here)
    apply allIn
    apply Expresses.imp ((C.more.here.lift.lift.opair C.more.more.more.here z).mem
      C.here.lift.lift.lift)
    apply allIn
    exact ((C.more.more.here.lift.lift.opair C.more.more.more.more.here z).mem
      C.here.lift.lift.lift.lift).iff
        (s a.lift.lift.lift.lift.lift C.more.more.more.here.lift
          C.more.more.more.more.here o.lift.lift.lift.lift.lift)
  · exact (n.lift.opair y.lift z).mem C.here

def plus (M a b c : Z) := iteration M (fun _ => suc M) a a b c
def times (M a b c : Z) := iteration M (fun x t u => plus M x t u) a (nat 0) b c

theorem plus_arith (z : ZFModel M) : Arith M (plus M) := by
  intro C A B D a b d o
  exact iterationFormula z (S:=fun _ => suc M) (fun _ t u _ => succFormula t u) a a b d o

theorem times_arith (z : ZFModel M) : Arith M (times M) := by
  intro C A B D a b d o
  exact iterationFormula z (plus_arith z) a o b d o

theorem plus_iff (z : ZFModel M) (a b : ℕ) {y : Z} (hy : y ∈ M) :
    plus M (nat a) (nat b) y ↔ nat (a+b) = y := by
  apply iteration_iff z (p:=fun n => nat (a+n)) (fun _ => z.nat_mem _) _ b hy
  intro i u hu
  rw [suc_iff z (z.nat_mem _) hu,Nat.add_succ,nat_suc (a+i),eq_comm]

theorem times_iff (z : ZFModel M) (a b : ℕ) {y : Z} (hy : y ∈ M) :
    times M (nat a) (nat b) y ↔ nat (a*b) = y := by
  have eq := iteration_iff z (S:=plus M) (a:=nat a) (p:=fun n => nat (a*n))
    (fun _ => z.nat_mem _) (fun i u hu => by
      rw [plus_iff z _ _ hu,Nat.mul_succ, Nat.add_comm a]) b hy
  simpa [times] using eq

end IU821Internal
