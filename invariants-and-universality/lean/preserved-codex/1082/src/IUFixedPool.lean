import IUCanonical

/-!
# Finite separation for the numerical comparison pool

The ground set needs the literal arithmetic pairing function used by the
label table. Finite graphs witness each computation of addition and
multiplication. Four instances of Separation form the three numerical tables
and the final set of candidates, with its default where no candidate exists.
-/

set_option autoImplicit false
noncomputable section

namespace IU1082.Conventional

open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet

local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both
local infixr:30 " ∨ₘ " => either
local infixr:25 " ⟹ₘ " => implies

namespace Pool

def succF (i j : Tm) : Fm :=
  i ∊ₘ j ∧ₘ Ab j fun u => u ≐ₘ i ∨ₘ u ∊ₘ i

def traceF (w zero a b c : Tm) (step : Tm → Tm → Fm) : Fm :=
  E fun g => pack b c ∊ₘ g ∧ₘ
    Ab w fun j => Ab w fun y => pack j y ∊ₘ g ⟹ₘ
      (j ≐ₘ zero ∧ₘ y ≐ₘ a) ∨ₘ
      Eb w fun i => Eb w fun x =>
        succF i j ∧ₘ pack i x ∊ₘ g ∧ₘ step x y

def tabF (w : Tm) (test : Tm → Tm → Tm → Fm) : Fm :=
  A fun s => separate s fun z =>
    Eb w fun a => Eb w fun b => Eb w fun c =>
      z ≐ₘ pack (pack a b) c ∧ₘ test a b c

def cell (t a b c : Tm) : Fm := pack (pack a b) c ∊ₘ t

def addSep : Formula :=
  (A fun w => A fun zero => tabF w fun a b c => traceF w zero a b c succF) 0

def mulSep : Formula :=
  (A fun w => A fun zero => A fun plus => tabF w fun a b c =>
    traceF w zero zero b c fun x y => cell plus x a y) 0

def pairSepF : Formula :=
  (A fun w => A fun plus => A fun times => tabF w fun a b c =>
    (a ∊ₘ b ∧ₘ Eb w fun t => cell times b b t ∧ₘ cell plus t a c) ∨ₘ
    (negation (a ∊ₘ b) ∧ₘ Eb w fun t => Eb w fun r =>
      cell times a a t ∧ₘ cell plus t a r ∧ₘ cell plus r b c)) 0

def candidateF (C O L D i j p : Tm) : Fm :=
  p ∊ₘ C ∧ₘ pack i p ∊ₘ D ∧ₘ
    Eb C fun q => pack q p ∊ₘ O ∧ₘ pack (pack q i) j ∊ₘ L

def poolSep : Formula :=
  (A fun w => A fun tab => A fun C => A fun O => A fun L =>
   A fun D => A fun e => A fun B => A fun s =>
    separate s fun z =>
      Eb w fun i => Eb w fun k => Eb w fun j => Eb B fun p =>
        z ≐ₘ pack (pack i k) p ∧ₘ cell tab i k j ∧ₘ
          (candidateF C O L D i j p ∨ₘ
            (negation (Eb C fun q => candidateF C O L D i j q) ∧ₘ p ≐ₘ e))) 0

end Pool

open Pool

def poolSentences : List Formula := [addSep, mulSep, pairSepF, poolSep]

theorem poolClosed (s : Formula) (hs : s ∈ poolSentences) : s.Scoped 0 := by
  simp only [poolSentences, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> decide

namespace Pool

variable {M : ZFSet.{0}}

theorem insert_mem (B : GroundBase M) {x y : ZFSet.{0}} (hx : x ∈ M) (hy : y ∈ M) :
    insert x y ∈ M := by
  have he : insert x y = ({x} : ZFSet) ∪ y := ZFSet.ext fun _ => by
    rw [mem_insert_iff, mem_union, mem_singleton]
  rw [he]
  exact B.union (B.singleton hx) hy

theorem omega_cases {x : ZFSet.{0}} (h : x ∈ ZFSet.omega) : ∃ i, nat i = x := by
  rw [omega_eq_nat_range] at h
  exact ZFSet.mem_range.mp h

def Succ (i j : ZFSet.{0}) : Prop :=
  i ∈ j ∧ ∀ u ∈ j, u = i ∨ u ∈ i

theorem succ_iff (i j : ℕ) : Succ (nat i) (nat j) ↔ i + 1 = j := by
  have hs : nat (i + 1) = insert (nat i) (nat i) := by
    rw [nat, Nat.cast_succ, Ordinal.toZFSet_add_one]
    rfl
  constructor
  · rintro ⟨h, hu⟩
    have hsub : nat i ⊆ nat j :=
      Ordinal.toZFSet_monotone (Ordinal.toZFSet_mem_toZFSet_iff.mp h).le
    apply nat_injective
    rw [hs]
    refine ZFSet.ext fun u => ?_
    rw [mem_insert_iff]
    exact ⟨fun hu' => hu'.elim (fun e => e.symm ▸ h) (fun e => hsub e), hu u⟩
  · rintro rfl
    rw [hs]
    exact ⟨mem_insert _ _, fun _ hu => mem_insert_iff.mp hu⟩

def Trace (M a b c : ZFSet.{0}) (step : ZFSet.{0} → ZFSet.{0} → Prop) : Prop :=
  ∃ g ∈ M, pair b c ∈ g ∧
    ∀ j ∈ ZFSet.omega, ∀ y ∈ ZFSet.omega, pair j y ∈ g →
      (j = nat 0 ∧ y = a) ∨
      ∃ i ∈ ZFSet.omega, ∃ x ∈ ZFSet.omega, Succ i j ∧ pair i x ∈ g ∧ step x y

private theorem prefix_graph (B : GroundBase M) (hn : ∀ i, nat i ∈ M)
    (f : ℕ → ℕ) (n : ℕ) :
    ∃ g ∈ M, ∀ i j, pair (nat i) (nat j) ∈ g ↔ i ≤ n ∧ f i = j := by
  induction n with
  | zero =>
    refine ⟨_, B.singleton (B.pair (hn 0) (hn (f 0))), fun i j => ?_⟩
    rw [mem_singleton, pair_inj, nat_injective.eq_iff, nat_injective.eq_iff, Nat.le_zero]
    exact and_congr_right fun h => by subst i; exact eq_comm
  | succ n ih =>
    obtain ⟨g, hg, h⟩ := ih
    refine ⟨_, insert_mem B (B.pair (hn (n+1)) (hn (f (n+1)))) hg, fun i j => ?_⟩
    rw [mem_insert_iff, pair_inj, nat_injective.eq_iff, nat_injective.eq_iff, h]
    constructor
    · rintro (⟨rfl, he⟩ | ⟨hi, he⟩)
      · exact ⟨le_rfl, he.symm⟩
      · exact ⟨Nat.le_succ_of_le hi, he⟩
    · rintro ⟨hi, rfl⟩
      rcases hi.eq_or_lt with rfl | hlt
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨Nat.le_of_lt_succ hlt, rfl⟩

theorem trace_iff (B : GroundBase M) (hn : ∀ i, nat i ∈ M)
    (f : ℕ → ℕ) (step : ZFSet.{0} → ZFSet.{0} → Prop)
    (hs : ∀ i j, step (nat (f i)) (nat j) ↔ f (i+1) = j)
    (b c : ℕ) :
    Trace M (nat (f 0)) (nat b) (nat c) step ↔ f b = c := by
  constructor
  · rintro ⟨g, _, h, H⟩
    induction b generalizing c with
    | zero =>
      rcases H _ (nat_omega 0) _ (nat_omega c) h with ⟨_, he⟩ | ⟨i, hi, _, _, hs', _⟩
      · exact nat_injective he.symm
      · obtain ⟨k, rfl⟩ := omega_cases hi
        exact (Nat.succ_ne_zero k ((succ_iff _ _).mp hs')).elim
    | succ b ih =>
      rcases H _ (nat_omega (b+1)) _ (nat_omega c) h with ⟨he, _⟩ | ⟨i, hi, x, hx, h1, h2, h3⟩
      · exact (Nat.succ_ne_zero b (nat_injective he)).elim
      · obtain ⟨k, rfl⟩ := omega_cases hi
        obtain ⟨l, rfl⟩ := omega_cases hx
        obtain rfl := Nat.succ.inj ((succ_iff _ _).mp h1)
        obtain rfl := ih l h2
        exact (hs _ _).mp h3
  · rintro rfl
    obtain ⟨g, hg, H⟩ := prefix_graph B hn f b
    refine ⟨g, hg, (H b _).mpr ⟨le_rfl, rfl⟩, ?_⟩
    intro j hj y hy h
    obtain ⟨n, rfl⟩ := omega_cases hj
    obtain ⟨k, rfl⟩ := omega_cases hy
    obtain ⟨hle, rfl⟩ := (H n k).mp h
    cases n with
    | zero => exact .inl ⟨rfl, rfl⟩
    | succ n =>
      exact .inr ⟨_, nat_omega n, _, nat_omega (f n), (succ_iff _ _).mpr rfl,
        (H n _).mpr ⟨Nat.le_of_succ_le hle, rfl⟩, (hs n _).mpr rfl⟩

def TableSep (M : ZFSet.{0}) (R : ZFSet.{0} → ZFSet.{0} → ZFSet.{0} → Prop) : Prop :=
  ∀ s ∈ M, ∃ t ∈ M, ∀ z ∈ M, z ∈ t ↔ z ∈ s ∧
    ∃ a ∈ ZFSet.omega, ∃ b ∈ ZFSet.omega, ∃ c ∈ ZFSet.omega,
      z = pair (pair a b) c ∧ R a b c

theorem table (P : InternalForcing M) (B : GroundBase M) (hw : ZFSet.omega ∈ M)
    (R : ZFSet.{0} → ZFSet.{0} → ZFSet.{0} → Prop) (hsep : TableSep M R)
    (f : ℕ → ℕ → ℕ) (hR : ∀ i j k, R (nat i) (nat j) (nat k) ↔ f i j = k) :
    ∃ t ∈ M, ∀ i j k, pair (pair (nat i) (nat j)) (nat k) ∈ t ↔ f i j = k := by
  have hs := B.prod (B.prod hw hw) hw
  obtain ⟨t, ht, h⟩ := hsep _ hs
  refine ⟨t, ht, fun i j k => ?_⟩
  have hz := pair_mem_prod.mpr
    ⟨pair_mem_prod.mpr ⟨nat_omega i, nat_omega j⟩, nat_omega k⟩
  rw [h _ (P.down hs hz), ← hR]
  constructor
  · rintro ⟨_, a, _, b, _, c, _, he, hr⟩
    obtain ⟨hab, rfl⟩ := pair_inj.mp he
    obtain ⟨rfl, rfl⟩ := pair_inj.mp hab
    exact hr
  · exact fun hr => ⟨hz, _, nat_omega i, _, nat_omega j, _, nat_omega k, rfl, hr⟩

theorem pool_eval (P : InternalForcing M) (hM : ModelsGround M)
    (h : ∀ s ∈ poolSentences, s.Realize M []) (s : Formula) (hs : s ∈ poolSentences) :
    s.eval M [] :=
  (realize_iff P (hM.base P) s (poolClosed s hs)).mp (h s hs)

end Pool

variable {M : ZFSet.{0}} (P : InternalForcing M) (hM : ModelsGround M)
  (h : ∀ s ∈ poolSentences, s.Realize M []) (hw : ZFSet.omega ∈ M)

include P hM h hw

theorem addTable :
    ∃ t ∈ M, ∀ i j k, pair (pair (nat i) (nat j)) (nat k) ∈ t ↔ i + j = k := by
  have B := groundBase P (hM.base P)
  have hn := fun i => P.down hw (nat_omega i)
  have hs : ∀ w ∈ M, ∀ z ∈ M, ∀ s ∈ M, ∃ t ∈ M, ∀ u ∈ M,
      u ∈ t ↔ u ∈ s ∧ ∃ a ∈ w, ∃ b ∈ w, ∃ c ∈ w, u = pair (pair a b) c ∧
        ∃ g ∈ M, pair b c ∈ g ∧ ∀ j ∈ w, ∀ y ∈ w, pair j y ∈ g →
          (j = z ∧ y = a) ∨ ∃ i ∈ w, ∃ x ∈ w, Succ i j ∧ pair i x ∈ g ∧ Succ x y :=
    pool_eval P hM h addSep (by simp [poolSentences])
  refine table P B hw (fun a b c => Trace M a b c Succ) (hs _ hw _ (hn 0)) (· + ·) ?_
  intro i j k
  exact trace_iff B hn (fun n => i + n) Succ (fun n m => succ_iff (i+n) m) j k

theorem mulTable :
    ∃ t ∈ M, ∀ i j k, pair (pair (nat i) (nat j)) (nat k) ∈ t ↔ i * j = k := by
  have B := groundBase P (hM.base P)
  have hn := fun i => P.down hw (nat_omega i)
  obtain ⟨plus, hp, he⟩ := addTable P hM h hw
  have hs : ∀ w ∈ M, ∀ z ∈ M, ∀ p ∈ M, ∀ s ∈ M, ∃ t ∈ M, ∀ u ∈ M,
      u ∈ t ↔ u ∈ s ∧ ∃ a ∈ w, ∃ b ∈ w, ∃ c ∈ w, u = pair (pair a b) c ∧
        ∃ g ∈ M, pair b c ∈ g ∧ ∀ j ∈ w, ∀ y ∈ w, pair j y ∈ g →
          (j = z ∧ y = z) ∨ ∃ i ∈ w, ∃ x ∈ w, Succ i j ∧ pair i x ∈ g ∧
            pair (pair x a) y ∈ p :=
    pool_eval P hM h mulSep (by simp [poolSentences])
  refine table P B hw (fun a b c => Trace M (nat 0) b c
    (fun x y => pair (pair x a) y ∈ plus)) (hs _ hw _ (hn 0) _ hp) (· * ·) ?_
  intro i j k
  exact trace_iff B hn (fun n => i * n) (fun x y => pair (pair x (nat i)) y ∈ plus)
    (fun n m => he (i*n) i m) j k

namespace Pool

def PairRelation (p m a b c : ZFSet.{0}) : Prop :=
  (a ∈ b ∧ ∃ t ∈ ZFSet.omega, pair (pair b b) t ∈ m ∧ pair (pair t a) c ∈ p) ∨
  (a ∉ b ∧ ∃ t ∈ ZFSet.omega, ∃ r ∈ ZFSet.omega,
    pair (pair a a) t ∈ m ∧ pair (pair t a) r ∈ p ∧ pair (pair r b) c ∈ p)

omit P hM h hw in
theorem pair_iff {p m : ZFSet.{0}}
    (hp : ∀ i j k, pair (pair (nat i) (nat j)) (nat k) ∈ p ↔ i + j = k)
    (hm : ∀ i j k, pair (pair (nat i) (nat j)) (nat k) ∈ m ↔ i * j = k)
    (i j k : ℕ) : PairRelation p m (nat i) (nat j) (nat k) ↔ Nat.pair i j = k := by
  have hlt : nat i ∈ nat j ↔ i < j := by
    rw [nat, nat, Ordinal.toZFSet_mem_toZFSet_iff, Nat.cast_lt]
  rw [PairRelation, Nat.pair]
  by_cases h : i < j
  · rw [ite_eq_left h, or_iff_left (fun hc => hc.1 (hlt.mpr h)), and_iff_right (hlt.mpr h)]
    constructor
    · rintro ⟨t, ht, ht', he⟩
      obtain ⟨n, rfl⟩ := omega_cases ht
      obtain rfl := (hm j j n).mp ht'
      exact (hp _ _ _).mp he
    · exact fun he => ⟨_, nat_omega (j*j), (hm _ _ _).mpr rfl, (hp _ _ _).mpr he⟩
  · have hn := mt hlt.mp h
    rw [ite_eq_right h, or_iff_right (fun hc => hn hc.1), and_iff_right hn]
    constructor
    · rintro ⟨t, ht, r, hr, ht', hr', he⟩
      obtain ⟨n, rfl⟩ := omega_cases ht
      obtain ⟨l, rfl⟩ := omega_cases hr
      obtain rfl := (hm i i n).mp ht'
      obtain rfl := (hp _ _ l).mp hr'
      exact (hp _ _ _).mp he
    · exact fun he => ⟨_, nat_omega (i*i), _, nat_omega (i*i+i), (hm _ _ _).mpr rfl,
        (hp _ _ _).mpr rfl, (hp _ _ _).mpr he⟩

end Pool

theorem pairTable :
    ∃ t ∈ M, ∀ i j k, pair (pair (nat i) (nat j)) (nat k) ∈ t ↔ Nat.pair i j = k := by
  obtain ⟨plus, hp, ep⟩ := addTable P hM h hw
  obtain ⟨times, hm, em⟩ := mulTable P hM h hw
  have hs : ∀ w ∈ M, ∀ p ∈ M, ∀ m ∈ M, ∀ s ∈ M, ∃ t ∈ M, ∀ u ∈ M,
      u ∈ t ↔ u ∈ s ∧ ∃ a ∈ w, ∃ b ∈ w, ∃ c ∈ w, u = pair (pair a b) c ∧
        ((a ∈ b ∧ ∃ r ∈ w, pair (pair b b) r ∈ m ∧ pair (pair r a) c ∈ p) ∨
        (a ∉ b ∧ ∃ r ∈ w, ∃ v ∈ w,
          pair (pair a a) r ∈ m ∧ pair (pair r a) v ∈ p ∧ pair (pair v b) c ∈ p)) :=
    pool_eval P hM h pairSepF (by simp [poolSentences])
  exact table P (groundBase P (hM.base P)) hw (PairRelation plus times)
    (hs _ hw _ hp _ hm) Nat.pair (pair_iff ep em)

namespace Pool

def Candidate (C O L D i j p : ZFSet.{0}) : Prop :=
  p ∈ C ∧ pair i p ∈ D ∧ ∃ q ∈ C, pair q p ∈ O ∧ pair (pair q i) j ∈ L

def Allowed (C O L D e i j p : ZFSet.{0}) : Prop :=
  Candidate C O L D i j p ∨ (¬∃ q ∈ C, Candidate C O L D i j q) ∧ p = e

omit P hM h hw in
theorem allowed_iff (C O L D e p : ZFSet.{0}) (n k : ℕ) :
    Allowed C O L D e (nat n) (nat (Nat.pair n k)) p ↔
    RandomRaw.allowed C O L D e n k p := by
  constructor
  · rintro (hp | ⟨hn, he⟩)
    · exact .inl hp
    · exact .inr ⟨fun ⟨q, hq⟩ => hn ⟨q, hq.1, hq⟩, he⟩
  · rintro (hp | ⟨hn, he⟩)
    · exact .inl hp
    · exact .inr ⟨fun ⟨q, _, hq⟩ => hn ⟨q, hq⟩, he⟩

def Test (w tab C O L D e B z : ZFSet.{0}) : Prop :=
  ∃ i ∈ w, ∃ k ∈ w, ∃ j ∈ w, ∃ p ∈ B,
    z = pair (pair i k) p ∧ pair (pair i k) j ∈ tab ∧ Allowed C O L D e i j p

omit P hM h hw in
theorem test_iff {tab : ZFSet.{0}}
    (htab : ∀ i j k, pair (pair (nat i) (nat j)) (nat k) ∈ tab ↔ Nat.pair i j = k)
    (C O L D e z : ZFSet.{0}) :
    Test ZFSet.omega tab C O L D e (insert e C) z ↔ z ∈ RandomRaw.pool C O L D e := by
  rw [RandomRaw.pool, mem_pairSep]
  constructor
  · rintro ⟨i, hi, k, hk, j, hj, p, hp, rfl, he, ha⟩
    obtain ⟨a, rfl⟩ := omega_cases hi
    obtain ⟨b, rfl⟩ := omega_cases hk
    obtain ⟨c, rfl⟩ := omega_cases hj
    obtain rfl := (htab a b c).mp he
    exact ⟨_, pair_mem_prod.mpr ⟨hi, hk⟩, _, hp, rfl, a, b, rfl, (allowed_iff _ _ _ _ _ _ _ _).mp ha⟩
  · rintro ⟨i, _, p, hp, rfl, a, b, rfl, ha⟩
    exact ⟨_, nat_omega a, _, nat_omega b, _, nat_omega (Nat.pair a b), _, hp,
      rfl, (htab _ _ _).mpr rfl, (allowed_iff _ _ _ _ _ _ _ _).mpr ha⟩

end Pool

theorem pools_of_sentences :
    ∀ C ∈ M, ∀ O ∈ M, ∀ L ∈ M, ∀ D ∈ M, ∀ e ∈ M, RandomRaw.pool C O L D e ∈ M := by
  intro C hC O hO L hL D hD e he
  have B := groundBase P (hM.base P)
  have hb := Pool.insert_mem B he hC
  have hs := B.prod (B.prod hw hw) hb
  obtain ⟨tab, ht, et⟩ := pairTable P hM h hw
  have sep : ∀ w ∈ M, ∀ t ∈ M, ∀ c ∈ M, ∀ o ∈ M, ∀ l ∈ M,
      ∀ d ∈ M, ∀ a ∈ M, ∀ b ∈ M, ∀ s ∈ M, ∃ r ∈ M, ∀ z ∈ M,
        z ∈ r ↔ z ∈ s ∧ Test w t c o l d a b z :=
    pool_eval P hM h poolSep (by simp [poolSentences])
  obtain ⟨r, hr, spec⟩ := sep _ hw _ ht _ hC _ hO _ hL _ hD _ he _ hb _ hs
  suffices r = RandomRaw.pool C O L D e by rwa [← this]
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    exact (test_iff et C O L D e z).mp ((spec z (P.down hr hz)).mp hz).2
  · intro hz
    have hprod : z ∈ prod (prod ZFSet.omega ZFSet.omega) (insert e C) := by
      obtain ⟨i, hi, p, hp, heq, _⟩ := mem_pairSep.mp hz
      exact mem_prod.mpr ⟨i, hi, p, hp, heq⟩
    exact (spec z (P.down hs hprod)).mpr ⟨hprod, (test_iff et C O L D e z).mpr hz⟩

end IU1082.Conventional
