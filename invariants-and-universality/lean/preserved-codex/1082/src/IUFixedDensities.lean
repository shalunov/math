import IUActualGround

/-!
## Ground decisions for the collapse certificates

Two Separation instances form dense sets of conditions deciding the
respective tests. The third instance forms a new set of tagged entries
inside a product bound determined by the certificate and the forcing.
-/

set_option autoImplicit false

namespace IU1082.Conventional

open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet

namespace Collapse

abbrev Z := ZFSet.{0}

def Child (M C O U j t r : Z) : Prop :=
  ∃ s ∈ C, ∃ v ∈ M, pair r s ∈ O ∧ pair (pair j s) v ∈ U ∧ pair v r ∈ t

def Available (M C O U j p : Z) : Prop :=
  ∃ r ∈ C, ∃ s ∈ C, ∃ v ∈ M, pair r p ∈ O ∧ pair r s ∈ O ∧ pair (pair j s) v ∈ U

def Blocked (M C O w R U i p : Z) : Prop :=
  ∃ j ∈ w, pair (pair j i) p ∈ R ∧ ¬ Available M C O U j p

def New (M C O w R U i p e : Z) : Prop :=
  ∃ j ∈ w, ∃ r ∈ C, ∃ s ∈ C, ∃ v ∈ M, e = pair v r ∧ pair r p ∈ O ∧
    pair (pair j i) r ∈ R ∧ pair r s ∈ O ∧ pair (pair j s) v ∈ U

local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both
local infixr:30 " ∨ₘ " => either
local infixr:25 " ⟹ₘ " => implies

def decision (c o : Tm) (test : Tm → Fm) (p : Tm) : Fm :=
  test p ∨ₘ Ab c fun q => pack q p ∊ₘ o ⟹ₘ negation (test q)

def childTest (c o u j t r : Tm) : Fm :=
  Eb c fun s => E fun v =>
    pack r s ∊ₘ o ∧ₘ pack (pack j s) v ∊ₘ u ∧ₘ pack v r ∊ₘ t

def availableTest (c o u j p : Tm) : Fm :=
  Eb c fun r => Eb c fun s => E fun v =>
    pack r p ∊ₘ o ∧ₘ pack r s ∊ₘ o ∧ₘ pack (pack j s) v ∊ₘ u

def blockedTest (c o w R u i p : Tm) : Fm :=
  Eb w fun j => pack (pack j i) p ∊ₘ R ∧ₘ negation (availableTest c o u j p)

def newTest (c o w R u i p e : Tm) : Fm :=
  Eb w fun j => Eb c fun r => Eb c fun s => E fun v =>
    e ≐ₘ pack v r ∧ₘ pack r p ∊ₘ o ∧ₘ pack (pack j i) r ∊ₘ R ∧ₘ
    pack r s ∊ₘ o ∧ₘ pack (pack j s) v ∊ₘ u

def childSeparation : Formula :=
  (A fun c => A fun o => A fun u => A fun j => A fun t =>
    separate c (decision c o (childTest c o u j t))) 0

def blockedSeparation : Formula :=
  (A fun c => A fun o => A fun w => A fun R => A fun u => A fun i =>
    separate c (decision c o (blockedTest c o w R u i))) 0

def newSeparation : Formula :=
  (A fun c => A fun o => A fun w => A fun R => A fun u => A fun i => A fun p => A fun d =>
    separate d (newTest c o w R u i p)) 0

end Collapse

def densitySentences : List Formula :=
  [Collapse.childSeparation, Collapse.blockedSeparation, Collapse.newSeparation]

theorem densityClosed (s : Formula) (hs : s ∈ densitySentences) : s.Scoped 0 := by
  simp only [densitySentences, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> decide

namespace Collapse

private def Decision (C O : Z) (test : Z → Prop) (p : Z) : Prop :=
  test p ∨ ∀ q ∈ C, pair q p ∈ O → ¬ test q

variable {M R U : Z} (P : InternalForcing M) (hM : ModelsGround M)
    (h : ∀ s ∈ densitySentences, s.Realize M []) (hw : ZFSet.omega ∈ M)
    (hR : R ∈ M) (hU : U ∈ M) {G : Set P.Conditions} (hG : Generic P G)

include P hM h in
private theorem density_eval (s : Formula) (hs : s ∈ densitySentences) : s.eval M [] :=
  (realize_iff P (hM.base P) s (densityClosed s hs)).mp (h s hs)

include hG in
private theorem meetDecision {test : Z → Prop}
    (sep : DecisionFormula.Separate M P.carrier (Decision P.carrier P.orderCode test)) :
    ∃ r ∈ G, test r.val ∨ ∀ q : P.Conditions, P.le q r → ¬ test q.val := by
  obtain ⟨D, hD, spec⟩ := sep
  have sub : D ⊆ P.carrier := fun {_} he => ((spec _ (P.down hD he)).mp he).1
  have atCond (p : P.Conditions) :
      p.val ∈ D ↔ test p.val ∨ ∀ q : P.Conditions, P.le q p → ¬ test q.val := by
    rw [spec _ (P.down P.carrier_mem p.property), and_iff_right p.property]
    exact or_congr Iff.rfl ⟨fun f q => f q.val q.property, fun f q hq => f ⟨q, hq⟩⟩
  obtain ⟨r, hr, hd⟩ := hG.meets hD sub (by
    intro p
    by_cases hp : ∃ q : P.Conditions, P.le q p ∧ test q.val
    · obtain ⟨q, hq, ht⟩ := hp
      exact ⟨q, hq, (atCond q).mpr (.inl ht)⟩
    · exact ⟨p, P.refl p, (atCond p).mpr (.inr fun q hq ht => hp ⟨q, hq, ht⟩)⟩)
  exact ⟨r, hr, (atCond r).mp hd⟩

include hM h hw hU hG in
theorem meetChild {j t : Z} (hj : j ∈ ZFSet.omega) (ht : t ∈ M) :
    ∃ r ∈ G, Child M P.carrier P.orderCode U j t r.val ∨
      ∀ q : P.Conditions, P.le q r → ¬ Child M P.carrier P.orderCode U j t q.val := by
  have sep : ∀ C ∈ M, ∀ O ∈ M, ∀ u ∈ M, ∀ k ∈ M, ∀ a ∈ M,
      DecisionFormula.Separate M C (Decision C O (Child M C O u k a)) :=
    density_eval P hM h childSeparation (by simp [densitySentences])
  exact meetDecision P hG (sep _ P.carrier_mem _ P.order_mem _ hU _ (P.down hw hj) _ ht)

include hM h hw hR hU hG in
theorem meetBlocked {i : Z} (hi : i ∈ ZFSet.omega) :
    ∃ r ∈ G, Blocked M P.carrier P.orderCode ZFSet.omega R U i r.val ∨
      ∀ q : P.Conditions, P.le q r → ¬ Blocked M P.carrier P.orderCode ZFSet.omega R U i q.val := by
  have sep : ∀ C ∈ M, ∀ O ∈ M, ∀ w ∈ M, ∀ a ∈ M, ∀ u ∈ M, ∀ k ∈ M,
      DecisionFormula.Separate M C (Decision C O (Blocked M C O w a u k)) :=
    density_eval P hM h blockedSeparation (by simp [densitySentences])
  exact meetDecision P hG (sep _ P.carrier_mem _ P.order_mem _ hw _ hR _ hU _ (P.down hw hi))

include hM h hw hR hU in
theorem newName {i : Z} (hi : i ∈ ZFSet.omega) (p : P.Conditions) :
    ∃ t ∈ M, ∀ e, e ∈ t ↔ New M P.carrier P.orderCode ZFSet.omega R U i p.val e := by
  have sep : ∀ C ∈ M, ∀ O ∈ M, ∀ w ∈ M, ∀ a ∈ M, ∀ u ∈ M, ∀ k ∈ M, ∀ q ∈ M, ∀ d ∈ M,
      DecisionFormula.Separate M d (New M C O w a u k q) :=
    density_eval P hM h newSeparation (by simp [densitySentences])
  have B := groundBase P (hM.base P)
  have bound := B.prod (B.sUnion (B.sUnion hU)) P.carrier_mem
  obtain ⟨t, ht, spec⟩ := sep _ P.carrier_mem _ P.order_mem _ hw _ hR _ hU
    _ (P.down hw hi) _ (P.down P.carrier_mem p.property) _ bound
  refine ⟨t, ht, fun e => ⟨fun he => ((spec _ (P.down ht he)).mp he).2, ?_⟩⟩
  rintro ⟨j, hj, r, hr, s, hs, v, hv, rfl, hrp, hji, hrs, he⟩
  have hval : v ∈ sUnion (sUnion U) :=
    mem_sUnion.mpr ⟨{pair j s, v}, mem_sUnion.mpr ⟨_, he, mem_pair.mpr (.inr rfl)⟩,
      mem_pair.mpr (.inr rfl)⟩
  exact (spec _ (B.pair hv (P.down P.carrier_mem hr))).mpr
    ⟨pair_mem_prod.mpr ⟨hval, hr⟩, j, hj, r, hr, s, hs, v, hv, rfl, hrp, hji, hrs, he⟩

end Collapse
end IU1082.Conventional
