import IUFixedRaw
import IUFixedBounded
import IUFixedGraphs
import IUCanonical

/-!
# The three canonical random forcing tables from dyadic comparisons

Positive ground codes are exactly the raw codes with a nonempty row of
majorities. For inclusion modulo null sets, the difference code is built
using a two-valued graph. A positive difference already belongs to the
carrier, so a transitive cover of the carrier bounds the graph search.
The labels reindex the original comparisons by the ground pairing table.
-/

set_option autoImplicit false
noncomputable section
namespace IU1082.Conventional

open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet RandomRaw
open InvariantsUniversality.JPCube (fairHaar)

namespace Projection

local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both
local infixr:30 " ∨ₘ " => either
local infixr:25 " ⟹ₘ " => implies

def arg (i : ℕ) : Tm := fun n => .var (n + i)

variable {M T : ZFSet.{0}} (P : InternalForcing M) (hM : ModelsGround M) (B : BoundedOps M)
    (h : ∀ s ∈ rawSentences, s.Realize M []) (hg : ∀ s ∈ graphSentences, s.Realize M [])
    (hT : T ∈ M) (spec : ∀ c : Code, c.raw ∈ M → ∀ k,
      pair c.raw (nat k) ∈ T ↔ Dyadic.majority c.denote k)

include P hM B h hT spec in
theorem carrier_mem : carrier M ∈ M := by
  obtain ⟨D, hD, hd⟩ := raw_of_sentences P hM h B.infinity
  have H := B.transfer ((Eb (arg 1) fun k => pack (arg 0) k ∊ₘ arg 2) 0) (by decide)
    [ZFSet.omega, T] (by simp [B.infinity, hT]) hD
    (fun p => ∃ k ∈ ZFSet.omega, pair p k ∈ T) (fun _ _ => Iff.rfl)
  suffices ZFSet.sep (fun p => ∃ k ∈ ZFSet.omega, pair p k ∈ T) D = carrier M by
    rwa [this] at H
  apply ZFSet.ext
  intro p
  rw [mem_sep, hd, carrier, mem_sep]
  constructor
  · rintro ⟨⟨hc, c, rfl⟩, k, hk, he⟩
    obtain ⟨i, rfl⟩ := Pool.omega_cases hk
    have hm := (spec c hc i).mp he
    refine ⟨hc, c, rfl, ?_⟩
    simpa only [Set.inter_self] using Dyadic.intersect c.measurable hm hm
  · rintro ⟨hc, c, rfl, hpos⟩
    obtain ⟨k, hk⟩ := Dyadic.exists_majority c.measurable hpos
    exact ⟨⟨hc, c, rfl⟩, _, nat_omega k, (spec c hc k).mpr hk⟩

def labelF : Formula :=
  (Eb (arg 1) fun p => Eb (arg 2) fun n => Eb (arg 2) fun z =>
    arg 0 ≐ₘ pack (pack p n) z ∧ₘ Eb (arg 2) fun k =>
      pack (pack n k) z ∊ₘ arg 3 ∧ₘ pack p k ∊ₘ arg 4) 0

def Label (C U T e : ZFSet.{0}) : Prop :=
  ∃ p ∈ C, ∃ n ∈ ZFSet.omega, ∃ z ∈ ZFSet.omega,
    e = pair (pair p n) z ∧ ∃ k ∈ ZFSet.omega, pair (pair n k) z ∈ U ∧ pair p k ∈ T

include P hM B h hT spec in
theorem labels_mem (hC : carrier M ∈ M) : ∃ L ∈ M, Labels M L := by
  have hp : ∀ s ∈ poolSentences, s.Realize M [] :=
    fun s hs => h s (List.mem_append.mpr (.inl hs))
  obtain ⟨U, hU, hu⟩ := pairTable P hM hp B.infinity
  have H := B.transfer labelF (by decide) [carrier M, ZFSet.omega, U, T]
    (by simp [hC, B.infinity, hU, hT]) (B.prod (B.prod hC B.infinity) B.infinity)
    (Label (carrier M) U T) (fun _ _ => Iff.rfl)
  refine ⟨_, H, ?_⟩
  intro p n z
  rw [mem_sep]
  constructor
  · rintro ⟨_, q, _, i, _, u, hu', e, j, hj, he, ht⟩
    obtain ⟨ep, rfl⟩ := pair_inj.mp e
    obtain ⟨rfl, rfl⟩ := pair_inj.mp ep
    obtain ⟨k, rfl⟩ := Pool.omega_cases hj
    obtain ⟨l, rfl⟩ := Pool.omega_cases hu'
    refine ⟨k, congrArg nat ((hu n k l).mp he).symm, (spec _ (ground p) k).mp ?_⟩
    rwa [raw]
  · rintro ⟨k, rfl, hk⟩
    refine ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨p.property, nat_omega n⟩, nat_omega _⟩,
      _, p.property, _, nat_omega n, _, nat_omega _, rfl, _, nat_omega k,
      (hu _ _ _).mpr rfl, ?_⟩
    simpa only [raw] using (spec _ (ground p) k).mpr hk

def stepF (w z a b g : Tm) : Fm :=
  (Ab w fun i => (i ≐ₘ z ⟹ₘ pack i a ∊ₘ g) ∧ₘ
    (negation (i ≐ₘ z) ⟹ₘ pack i b ∊ₘ g)) ∧ₘ
  Ab g fun e => Eb w fun i =>
    (i ≐ₘ z ∧ₘ e ≐ₘ pack i a) ∨ₘ (negation (i ≐ₘ z) ∧ₘ e ≐ₘ pack i b)

def Step (a b g : ZFSet.{0}) : Prop :=
  (∀ i ∈ ZFSet.omega, (i = nat 0 → pair i a ∈ g) ∧ (i ≠ nat 0 → pair i b ∈ g)) ∧
  ∀ e ∈ g, ∃ i ∈ ZFSet.omega, (i = nat 0 ∧ e = pair i a) ∨ (i ≠ nat 0 ∧ e = pair i b)

theorem step_iff (a b g : ZFSet.{0}) :
    Step a b g ↔ g = graph (fun i => if i = 0 then a else b) := by
  constructor
  · rintro ⟨h, h'⟩
    apply ZFSet.ext
    intro e
    constructor
    · intro he
      obtain ⟨i, hi, hi'⟩ := h' _ he
      obtain ⟨n, rfl⟩ := Pool.omega_cases hi
      rcases hi' with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
      · exact (mem_graph _ n _).mpr (ite_eq_left (nat_injective hn))
      · exact (mem_graph _ n _).mpr (ite_eq_right (fun e => hn (congrArg nat e)))
    · intro he
      obtain ⟨n, rfl⟩ := ZFSet.mem_range.mp he
      by_cases hn : n = 0
      · simp only [ite_eq_left hn]
        exact (h _ (nat_omega n)).1 (congrArg nat hn)
      · simp only [ite_eq_right hn]
        exact (h _ (nat_omega n)).2 (fun e => hn (nat_injective e))
  · rintro rfl
    constructor
    · intro i hi
      obtain ⟨n, rfl⟩ := Pool.omega_cases hi
      exact ⟨fun he => (mem_graph _ n _).mpr (ite_eq_left (nat_injective he)),
        fun he => (mem_graph _ n _).mpr (ite_eq_right (fun e => he (congrArg nat e)))⟩
    · intro e he
      obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp he
      refine ⟨_, nat_omega i, ?_⟩
      by_cases hi : i = 0
      · exact .inl ⟨congrArg nat hi, congrArg _ (ite_eq_left hi)⟩
      · exact .inr ⟨fun he => hi (nat_injective he), congrArg _ (ite_eq_right hi)⟩

def diffGraph (p q : ZFSet.{0}) : ZFSet.{0} :=
  graph fun i => if i = 0 then pair (nat 0) p else pair (nat 0) (pair (nat 0) q)

theorem diff_raw (c d : Code) :
    (c.meet d.neg).raw = pair (nat 0) (pair (nat 1) (diffGraph c.raw d.raw)) := by
  unfold Code.meet
  rw [Code.raw, Code.raw]
  refine congrArg _ (congrArg _ (congrArg graph (funext fun i => ?_)))
  split <;> rfl

def Detect (C E p q : ZFSet.{0}) : Prop :=
  ∃ g ∈ E, Step (pair (nat 0) p) (pair (nat 0) (pair (nat 0) q)) g ∧
    pair (nat 0) (pair (nat 1) g) ∈ C

include P hM B hg in
theorem detect_iff {E : ZFSet.{0}} (hc : carrier M ∈ E)
    (tr : ∀ a ∈ E, ∀ b ∈ a, b ∈ E) (p q : ↥(carrier M)) :
    Detect (carrier M) E p.val q.val ↔ pair p.val q.val ∉ order M := by
  have eq : ((code p).meet (code q).neg).raw =
      pair (nat 0) (pair (nat 1) (diffGraph p.val q.val)) := by
    rw [diff_raw, raw, raw]
  have diff : ((code p).meet (code q).neg).denote = (code p).denote \ (code q).denote := by
    rw [Code.denote_meet]
    rfl
  rw [order_iff, ← diff]
  constructor
  · rintro ⟨g, _, hs, hm⟩
    have eg : g = diffGraph p.val q.val := (step_iff _ _ _).mp hs
    rw [eg, ← eq] at hm
    obtain ⟨c, ec, hp⟩ := (mem_sep.mp hm).2
    rwa [Code.raw_injective ec] at hp
  · intro hp
    have hn (i : ℕ) := P.down B.infinity (nat_omega i)
    have ha := B.pair (hn 0) (show p.val ∈ M from (mem_sep.mp p.property).1)
    have hb := B.pair (hn 0) (B.pair (hn 0) (show q.val ∈ M from (mem_sep.mp q.property).1))
    have hg' : diffGraph p.val q.val ∈ M := step_of_sentences P hM hg B.infinity _ ha _ hb
    have hm : pair (nat 0) (pair (nat 1) (diffGraph p.val q.val)) ∈ carrier M :=
      mem_sep.mpr ⟨B.pair (hn 0) (B.pair (hn 1) hg'), _, eq, hp⟩
    have right {a b : ZFSet.{0}} (he : pair a b ∈ E) : b ∈ E := by
      have hs : ({a, b} : ZFSet) ∈ E := tr _ he _ (mem_pair.mpr (.inr rfl))
      exact tr _ hs _ (mem_pair.mpr (.inr rfl))
    exact ⟨_, right (right (tr _ hc _ hm)), (step_iff _ _ _).mpr rfl, hm⟩

def orderF : Formula :=
  let C := arg 1
  let E := arg 2
  let w := arg 3
  let z := arg 4
  let o := arg 5
  (Ab C fun p => Ab C fun q => arg 0 ≐ₘ pack p q ⟹ₘ
    negation (Eb E fun g => stepF w z (pack z p) (pack z (pack z q)) g ∧ₘ
      pack z (pack o g) ∊ₘ C)) 0

include P hM B hg in
theorem order_mem (hC : carrier M ∈ M) : order M ∈ M := by
  obtain ⟨E, hE, hc, tr⟩ := transitiveCover P (hM.checkFragment P) hC
  have hn (i : ℕ) := P.down B.infinity (nat_omega i)
  have det := detect_iff P hM B hg hc tr
  have H := B.transfer orderF (by decide) [carrier M, E, ZFSet.omega, nat 0, nat 1]
    (by simp [hC, hE, B.infinity, hn]) (B.prod hC hC) (fun z => z ∈ order M) (by
      intro z hz
      change (∀ p ∈ carrier M, ∀ q ∈ carrier M, z = pair p q →
        ¬ Detect (carrier M) E p q) ↔ z ∈ order M
      constructor
      · intro h
        obtain ⟨p, hp, q, hq, rfl⟩ := mem_prod.mp hz
        exact of_not_not (fun hnot => h p hp q hq rfl ((det ⟨p, hp⟩ ⟨q, hq⟩).mpr hnot))
      · rintro hm p hp q hq rfl hd
        exact (det ⟨p, hp⟩ ⟨q, hq⟩).mp hd hm)
  suffices ZFSet.sep (fun z => z ∈ order M) (prod (carrier M) (carrier M)) = order M by
    rwa [this] at H
  apply ZFSet.ext
  intro z
  rw [mem_sep]
  refine ⟨And.right, fun hz => ⟨?_, hz⟩⟩
  obtain ⟨p, hp, q, hq, rfl, _⟩ := mem_pairSep.mp hz
  exact pair_mem_prod.mpr ⟨hp, hq⟩

end Projection

theorem projection {M : ZFSet.{0}} (P : InternalForcing M) (hM : ModelsGround M)
    (B : BoundedOps M) (h : ∀ s ∈ rawSentences, s.Realize M [])
    (hg : ∀ s ∈ graphSentences, s.Realize M []) {T : ZFSet.{0}} (hT : T ∈ M)
    (spec : ∀ c : Code, c.raw ∈ M → ∀ k,
      pair c.raw (nat k) ∈ T ↔ Dyadic.majority c.denote k) :
    RandomRaw.carrier M ∈ M ∧ RandomRaw.order M ∈ M ∧ ∃ L ∈ M, RandomRaw.Labels M L := by
  have hC := Projection.carrier_mem P hM B h hT spec
  exact ⟨hC, Projection.order_mem P hM B hg hC, Projection.labels_mem P hM B h hT spec hC⟩

end IU1082.Conventional
