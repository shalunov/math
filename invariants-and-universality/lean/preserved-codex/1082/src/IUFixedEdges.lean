import IUFixedPool
import IUFixedDecision
import IUActualGround

/-!
# One ground table for marked predecessor edges

The same condition certifies the diagonal mark and the relation bit.
The separating predicate uses only the ground check graph on ω, the
arithmetic pairing table, the forcing codes and the given name.
-/

set_option autoImplicit false
namespace IU1082.Conventional

open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet

local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both

namespace Edges

def bitF (w C O F T τ j i p : Tm) : Fm :=
  Eb w fun u => Pool.cell T j i u ∧ₘ
    E fun σ => pack u σ ∊ₘ F ∧ₘ forcesMem C O p σ τ

def sentence : Formula :=
  (A fun w => A fun C => A fun O => A fun F => A fun T => A fun τ => A fun S =>
    separate S fun z =>
      Eb w fun j => Eb w fun i => Eb C fun p =>
        z ≐ₘ pack (pack j i) p ∧ₘ negation (j ≐ₘ i) ∧ₘ
        bitF w C O F T τ j j p ∧ₘ bitF w C O F T τ j i p) 0

def Bit (M w C O F T τ j i p : ZFSet.{0}) : Prop :=
  ∃ u ∈ w, pair (pair j i) u ∈ T ∧
    ∃ σ ∈ M, pair u σ ∈ F ∧ DecisionFormula.Member M C O p σ τ

def Test (M w C O F T τ z : ZFSet.{0}) : Prop :=
  ∃ j ∈ w, ∃ i ∈ w, ∃ p ∈ C,
    z = pair (pair j i) p ∧ j ≠ i ∧
    Bit M w C O F T τ j j p ∧ Bit M w C O F T τ j i p

end Edges

def edgeSentences : List Formula := [Edges.sentence]

theorem edgeClosed (s : Formula) (hs : s ∈ edgeSentences) : s.Scoped 0 := by
  obtain rfl := List.mem_singleton.mp hs
  decide

variable {M : ZFSet.{0}} (P : InternalForcing M) (hM : ModelsGround M)

namespace Edges

include hM in
theorem bit_iff {F T τ : ZFSet.{0}} (hF : CheckFormula.Covers M P.carrier ZFSet.omega F)
    (hT : ∀ a b k, pair (pair (nat a) (nat b)) (nat k) ∈ T ↔ Nat.pair a b = k)
    (hτ : τ ∈ M) (j i : ℕ) (p : P.Conditions) :
    Bit M ZFSet.omega P.carrier P.orderCode F T τ (nat j) (nat i) p.val ↔
      AtomicForcesMem P p (checkName P (nat (Nat.pair j i))) τ := by
  have B := (hM.checkFragment P).toGroundBase
  have hc := CheckFormula.correct P B hF.1
  constructor
  · rintro ⟨u, hu, hpair, σ, hσ, he, hm⟩
    obtain ⟨n, rfl⟩ := Pool.omega_cases hu
    obtain rfl := (hT j i n).mp hpair
    obtain rfl := CheckFormula.value_eq P B hF.1 he
    exact (DecisionFormula.member_iff P (hM.eqFragment P) p hσ hτ).mp hm
  · intro hm
    have he := (CheckFormula.entry P hc (CheckFormula.canonical P B hF)).2.2
      _ (nat_omega (Nat.pair j i))
    have hσ := (CheckFormula.entry P hc he).2.1
    exact ⟨_, nat_omega (Nat.pair j i), (hT _ _ _).mpr rfl, _, hσ, he,
      (DecisionFormula.member_iff P (hM.eqFragment P) p hσ hτ).mpr hm⟩

end Edges

variable (h : ∀ s ∈ edgeSentences, s.Realize M [])
    (hp : ∀ s ∈ poolSentences, s.Realize M []) (hw : ZFSet.omega ∈ M)

include hM h hp hw

/-- The table is fixed before a generic filter is supplied. -/
theorem Edges.table {τ : ZFSet.{0}} (hτ : τ ∈ M) :
    ∃ R ∈ M, ∀ j i : ℕ, ∀ p : P.Conditions,
      pair (pair (nat j) (nat i)) p.val ∈ R ↔ j ≠ i ∧
        AtomicForcesMem P p (checkName P (nat (Nat.pair j j))) τ ∧
        AtomicForcesMem P p (checkName P (nat (Nat.pair j i))) τ := by
  have hs : Edges.sentence ∈ edgeSentences := .head _
  have sep : ∀ w ∈ M, ∀ C ∈ M, ∀ O ∈ M, ∀ F ∈ M, ∀ T ∈ M, ∀ t ∈ M, ∀ S ∈ M,
      DecisionFormula.Separate M S (Edges.Test M w C O F T t) :=
    (realize_iff P (hM.base P) _ (edgeClosed _ hs)).mp (h _ hs)
  have B := hM.checkFragment P
  obtain ⟨F, hF, eF⟩ := checkGraph P B hw
  obtain ⟨T, hT, eT⟩ := pairTable P hM hp hw
  have hS := B.prod (B.prod hw hw) P.carrier_mem
  obtain ⟨R, hR, eR⟩ := sep _ hw _ P.carrier_mem _ P.order_mem _ hF _ hT _ hτ _ hS
  refine ⟨R, hR, fun j i p => ?_⟩
  have hz := pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨nat_omega j, nat_omega i⟩, p.property⟩
  rw [eR _ (P.down hS hz), and_iff_right hz,
    ← Edges.bit_iff P hM eF eT hτ j j p, ← Edges.bit_iff P hM eF eT hτ j i p]
  constructor
  · rintro ⟨a, _, b, _, r, _, he, hne, h1, h2⟩
    obtain ⟨hab, rfl⟩ := pair_inj.mp he
    obtain ⟨rfl, rfl⟩ := pair_inj.mp hab
    exact ⟨fun e => hne (congrArg nat e), h1, h2⟩
  · exact fun ⟨hne, h1, h2⟩ => ⟨_, nat_omega j, _, nat_omega i, _, p.property, rfl,
      fun e => hne (nat_injective e), h1, h2⟩

theorem edges_of_sentences {G : Set P.Conditions} (hG : Generic P G)
    {c : ZFSet.{0}} (hc : c ∈ extension P G) :
    ∃ R ∈ M, (∀ j i : ℕ, ∀ p q : P.Conditions,
      pair (pair (nat j) (nat i)) p.val ∈ R → P.le q p →
        pair (pair (nat j) (nat i)) q.val ∈ R) ∧
      (∀ j i : ℕ, (∃ p ∈ G, pair (pair (nat j) (nat i)) p.val ∈ R) ↔
        j ≠ i ∧ nat (Nat.pair j j) ∈ c ∧ nat (Nat.pair j i) ∈ c) := by
  obtain ⟨τ, hτ, _, rfl⟩ := (mem_extension P G c).mp hc
  obtain ⟨R, hR, spec⟩ := Edges.table P hM h hp hw hτ
  have bit (k : ℕ) : nat k ∈ val P G τ ↔
      ∃ p ∈ G, AtomicForcesMem P p (checkName P (nat k)) τ := by
    have truth := ground_atomic_mem P hM hG
      (checkName_mem P (hM.checkFragment P) (P.down hw (nat_omega k))) hτ
    rwa [val_checkName P G hG.nonempty] at truth
  refine ⟨R, hR, ?_, ?_⟩
  · intro j i p q he hqp
    obtain ⟨hne, hm, hr⟩ := (spec j i p).mp he
    exact (spec j i q).mpr ⟨hne, atomicForcesMem_mono hqp hm, atomicForcesMem_mono hqp hr⟩
  · intro j i
    rw [bit, bit]
    constructor
    · rintro ⟨p, hpG, he⟩
      obtain ⟨hne, hm, hr⟩ := (spec j i p).mp he
      exact ⟨hne, ⟨p, hpG, hm⟩, p, hpG, hr⟩
    · rintro ⟨hne, ⟨p, hpG, hm⟩, q, hqG, hr⟩
      obtain ⟨r, hrG, hrp, hrq⟩ := hG.directed hpG hqG
      exact ⟨r, hrG, (spec j i r).mpr
        ⟨hne, atomicForcesMem_mono hrp hm, atomicForcesMem_mono hrq hr⟩⟩

end IU1082.Conventional
