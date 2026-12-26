import IUReadout
import IUOrdinal

/-!
# The canonical random forcing of a transitive set

The carrier is all positive ground codes, with the preorder of inclusion
modulo null sets. Only the actual ground presentation and fixed operations
of the finite fragment occur as hypotheses. In particular the choice
instance acts on ordinary set relations on pairs of natural numbers.
-/

noncomputable section
namespace IU1082
open IUActualGroundForcing ZFSet MeasureTheory
open InvariantsUniversality.JPCube (fairHaar)
open scoped Classical

variable {M : ZFSet.{0}}

namespace RandomRaw

def carrier (M : ZFSet.{0}) : ZFSet.{0} :=
  M.sep fun p => ∃ c : Code, c.raw = p ∧ fairHaar c.denote ≠ 0

def order (M : ZFSet.{0}) : ZFSet.{0} :=
  pairSep (fun p q => ∃ c d : Code, c.raw = p ∧ d.raw = q ∧
    fairHaar (c.denote \ d.denote) = 0) (carrier M) (carrier M)

def code (p : ↥(carrier M)) : Code := Classical.choose (mem_sep.mp p.property).2

theorem raw (p : ↥(carrier M)) : (code p).raw = p.val :=
  (Classical.choose_spec (mem_sep.mp p.property).2).1

theorem positive (p : ↥(carrier M)) : fairHaar (code p).denote ≠ 0 :=
  (Classical.choose_spec (mem_sep.mp p.property).2).2

theorem ground (p : ↥(carrier M)) : (code p).raw ∈ M := by
  rw [raw]
  exact (mem_sep.mp p.property).1

theorem all (c : Code) (hc : c.raw ∈ M) (hp : fairHaar c.denote ≠ 0) :
    ∃ p : ↥(carrier M), code p = c := by
  have h : c.raw ∈ carrier M := mem_sep.mpr ⟨hc,c,rfl,hp⟩
  exact ⟨⟨c.raw,h⟩,Code.raw_injective (raw ⟨c.raw,h⟩)⟩

theorem order_iff (p q : ↥(carrier M)) :
    pair p.val q.val ∈ order M ↔ fairHaar ((code p).denote \ (code q).denote) = 0 := by
  rw [order,mem_pairSep]
  constructor
  · rintro ⟨x,_,y,_,he,c,d,hc,hd,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp he
    rw [Code.raw_injective (hc.trans (raw p).symm),
      Code.raw_injective (hd.trans (raw q).symm)] at h
    exact h
  · intro h
    exact ⟨_,p.property,_,q.property,rfl,code p,code q,raw p,raw q,h⟩

theorem order_trans {p q r : ↥(carrier M)} (hp : pair p.val q.val ∈ order M)
    (hq : pair q.val r.val ∈ order M) : pair p.val r.val ∈ order M := by
  apply (order_iff p r).mpr
  refine measure_mono_null ?_ (measure_union_null ((order_iff p q).mp hp) ((order_iff q r).mp hq))
  rintro z ⟨hz,hn⟩
  by_cases h : z ∈ (code q).denote
  · exact Or.inr ⟨h,hn⟩
  · exact Or.inl ⟨hz,h⟩

/-- Ground comparison table with the same indexing as the ordinal argument. -/
def Labels (M L : ZFSet.{0}) : Prop :=
  ∀ (p : ↥(carrier M)) n z, pair (pair p.val (nat n)) z ∈ L ↔
    ∃ k, z = nat (Nat.pair n k) ∧ Dyadic.majority (code p).denote k

/-- The only tests are membership in D, the order, and the comparison table. -/
def candidate (C O L D : ZFSet.{0}) (n k : ℕ) (p : ZFSet.{0}) : Prop :=
  p ∈ C ∧ pair (nat n) p ∈ D ∧ ∃ q ∈ C, pair q p ∈ O ∧
    pair (pair q (nat n)) (nat (Nat.pair n k)) ∈ L

def allowed (C O L D e : ZFSet.{0}) (n k : ℕ) (p : ZFSet.{0}) : Prop :=
  candidate C O L D n k p ∨ (¬∃ q, candidate C O L D n k q) ∧ p = e

def pool (C O L D e : ZFSet.{0}) : ZFSet.{0} :=
  pairSep (fun i p => ∃ n k, i = pair (nat n) (nat k) ∧ allowed C O L D e n k p)
    (prod ZFSet.omega ZFSet.omega) (insert e C)

theorem mem_pool (C O L D e : ZFSet.{0}) (n k : ℕ) (p : ZFSet.{0}) :
    pair (pair (nat n) (nat k)) p ∈ pool C O L D e ↔ allowed C O L D e n k p := by
  rw [pool,mem_pairSep]
  constructor
  · rintro ⟨i,_,q,_,he,r,s,hi,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp he
    obtain ⟨hr,hs⟩ := pair_inj.mp hi
    rwa [nat_injective hr,nat_injective hs]
  · intro h
    refine ⟨_,pair_mem_prod.mpr ⟨nat_omega n,nat_omega k⟩,_,?_,rfl,n,k,rfl,h⟩
    rcases h with h | h
    · exact mem_insert_of_mem _ h.1
    · exact mem_insert_iff.mpr (Or.inl h.2)

theorem pool_total (C O L D e : ZFSet.{0}) (n k : ℕ) :
    ∃ p, pair (pair (nat n) (nat k)) p ∈ pool C O L D e := by
  by_cases h : ∃ p, candidate C O L D n k p
  · obtain ⟨p,hp⟩ := h
    exact ⟨p,(mem_pool _ _ _ _ _ _ _ _).mpr (Or.inl hp)⟩
  · exact ⟨e,(mem_pool _ _ _ _ _ _ _ _).mpr (Or.inr ⟨h,rfl⟩)⟩

/-- Countable choice on a ground relation, presented as a matrix of raw sets. -/
def MatrixChoice (M : ZFSet.{0}) : Prop :=
  ∀ H ∈ M, (∀ n k, ∃ p, pair (pair (nat n) (nat k)) p ∈ H) →
    ∃ s : ℕ → ℕ → ZFSet.{0}, graph (fun n => graph (s n)) ∈ M ∧
      ∀ n k, pair (pair (nat n) (nat k)) (s n k) ∈ H

/-- One relational product with restriction. F is used later as a graph
of the check-name recursion, with the carrier as the set C. -/
def Restrict (M : ZFSet.{0}) : Prop :=
  ∀ C ∈ M, ∀ F ∈ M, ∀ S ∈ M, ∃ T ∈ M, ∀ z ∈ M, z ∈ T ↔
    ∃ i ∈ ZFSet.omega, ∃ w ∈ M, pair i w ∈ F ∧ ∃ p ∈ C, pair i p ∈ S ∧ z = pair w p

end RandomRaw

/-- The extra finite fragment for random forcing. Carrier, order and numerical
tests express the required analytic absoluteness. The remaining operations
are on ground sets and internal graphs only. -/
structure RandomFragment (M : ZFSet.{0}) : Prop where
  count : Countable (↥M)
  transitive : M.IsTransitive
  models : ModelsGround M
  positive : RandomRaw.carrier M ∈ M
  order : RandomRaw.order M ∈ M
  labels : ∃ L ∈ M, RandomRaw.Labels M L
  infinity : ZFSet.omega ∈ M
  identity : graph nat ∈ M
  step : ∀ a ∈ M, ∀ b ∈ M, graph (fun n => if n = 0 then a else b) ∈ M
  tag : ∀ a ∈ M, ∀ s, graph s ∈ M → graph (fun n => pair a (s n)) ∈ M
  restrict : RandomRaw.Restrict M
  pools : ∀ C ∈ M, ∀ O ∈ M, ∀ L ∈ M, ∀ D ∈ M, ∀ e ∈ M, RandomRaw.pool C O L D e ∈ M
  choice : RandomRaw.MatrixChoice M

namespace RandomFragment
open RandomRaw

variable (h : RandomFragment M)

def forcing : InternalForcing M where
  down := fun hy hx => h.transitive.mem_trans hx hy
  carrier := carrier M
  orderCode := RandomRaw.order M
  carrier_mem := h.positive
  order_mem := h.order
  order_sub := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl,_⟩ := mem_pairSep.mp hz
    exact pair_mem_prod.mpr ⟨hx,hy⟩
  refl := fun p => (order_iff p p).mpr (by simp)
  trans := fun hp hq => order_trans hp hq

include h
theorem base : GroundBase M := (h.models.checkFragment h.forcing).toGroundBase

theorem nat_mem (n : ℕ) : nat n ∈ M := h.forcing.down h.infinity (nat_omega n)

theorem meet_mem {a b : Code} (ha : a.raw ∈ M) (hb : b.raw ∈ M) :
    (a.meet b).raw ∈ M := by
  have hn : a.neg.raw ∈ M := h.base.pair (h.nat_mem 0) ha
  have hm : b.neg.raw ∈ M := h.base.pair (h.nat_mem 0) hb
  have hu := h.step _ hn _ hm
  have he : (fun n : ℕ => (if n = 0 then a.neg else b.neg).raw) =
      (fun n => if n = 0 then a.neg.raw else b.neg.raw) := by
    funext n
    split <;> rfl
  rw [← he] at hu
  exact h.base.pair (h.nat_mem 0) (h.base.pair (h.nat_mem 1) hu)

theorem empty_mem : Code.empty.raw ∈ M :=
  h.meet_mem (a := .bit 0) (b := (.bit 0 : Code).neg) (h.nat_mem 0)
    (h.base.pair (h.nat_mem 0) (h.nat_mem 0))

theorem check_mem {a : ZFSet.{0}} (ha : a ∈ M) : checkName h.forcing a ∈ M :=
  checkName_mem h.forcing (h.models.checkFragment h.forcing) ha

/-- Use the check graph at ω, so the restriction to positive conditions
and reindexing have no external functions as model parameters. -/
theorem restrict_mem {s : ℕ → ZFSet.{0}} (hs : graph s ∈ M) :
    bitsName h.forcing s ∈ M := by
  obtain ⟨F,hF,hc⟩ := checkGraph h.forcing (h.models.checkFragment h.forcing) h.infinity
  obtain ⟨T,hT,ht⟩ := h.restrict _ h.positive F hF _ hs
  have hd := (CheckFormula.entry h.forcing (CheckFormula.correct h.forcing h.base hc.1)
    (CheckFormula.canonical h.forcing h.base hc)).2.2
  suffices T = bitsName h.forcing s by rwa [← this]
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨i,hi,w,_,hw,p,hp,he,rfl⟩ := (ht _ (h.forcing.down hT hz)).mp hz
    rw [omega_eq_nat_range] at hi
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hi
    obtain rfl := (mem_graph _ _ _).mp he
    rw [CheckFormula.value_eq h.forcing h.base hc.1 hw]
    exact ZFSet.mem_range.mpr ⟨⟨n,hp⟩,rfl⟩
  · intro hz
    obtain ⟨⟨n,hn⟩,rfl⟩ := ZFSet.mem_range.mp hz
    have hp := h.check_mem (h.nat_mem n)
    have hm := h.base.pair hp (h.forcing.down h.positive hn)
    exact (ht _ hm).mpr ⟨_,nat_omega n,_,hp,hd _ (nat_omega n),_,hn,(mem_graph s n _).mpr rfl,rfl⟩

theorem candidate_iff {L : ZFSet.{0}} (hl : Labels M L) (D : ZFSet.{0})
    (n k : ℕ) (x : ZFSet.{0}) :
    candidate (carrier M) (RandomRaw.order M) L D n k x ↔
      ∃ p, eligible h.forcing code D n k p ∧ p.val = x := by
  constructor
  · rintro ⟨hx,hD,q,hq,hqp,ht⟩
    obtain ⟨j,e,hj⟩ := (hl ⟨q,hq⟩ n _).mp ht
    obtain rfl := (Nat.pair_eq_pair.mp (nat_injective e)).2
    exact ⟨⟨x,hx⟩,⟨hD,⟨q,hq⟩,hqp,hj⟩,rfl⟩
  · rintro ⟨p,⟨hD,q,hqp,hq⟩,rfl⟩
    exact ⟨p.property,hD,_,q.property,hqp,(hl q n _).mpr ⟨k,rfl,hq⟩⟩

theorem decode {L D : ZFSet.{0}} (hl : Labels M L) {n k : ℕ} {z : ZFSet.{0}}
    (hz : allowed (carrier M) (RandomRaw.order M) L D Code.empty.raw n k z) :
    ∃ c : Code, c.raw = z ∧
      ((∃ p, eligible h.forcing code D n k p ∧ c = code p) ∨
       (¬∃ p, eligible h.forcing code D n k p) ∧ c = Code.empty) := by
  rcases hz with hpos | ⟨hn,rfl⟩
  · obtain ⟨p,hp,rfl⟩ := (h.candidate_iff hl _ _ _ _).mp hpos
    exact ⟨code p,raw p,Or.inl ⟨p,hp,rfl⟩⟩
  · refine ⟨Code.empty,rfl,Or.inr ⟨?_,rfl⟩⟩
    rintro ⟨p,hp⟩
    exact hn ⟨_,(h.candidate_iff hl D n k _).mpr ⟨p,hp,rfl⟩⟩

theorem choose {D : ZFSet.{0}} (hd : D ∈ M) :
    ∃ s : ℕ → ℕ → Code, graph (fun i => graph (fun j => (s i j).raw)) ∈ M ∧
      ∀ n k, (∃ p, eligible h.forcing code D n k p ∧ s n k = code p) ∨
        (¬∃ p, eligible h.forcing code D n k p) ∧ s n k = Code.empty := by
  obtain ⟨L,hL,hl⟩ := h.labels
  have H := h.pools _ h.positive _ h.order L hL D hd _ h.empty_mem
  obtain ⟨s,hs,hc⟩ := h.choice _ H (pool_total _ _ _ _ _)
  choose t ht he using fun n k => h.decode hl ((mem_pool _ _ _ _ _ n k _).mp (hc n k))
  refine ⟨t,?_,he⟩
  have eq : (fun i => graph (fun j => (t i j).raw)) = (fun i => graph (s i)) :=
    funext fun i => congrArg graph (funext (ht i))
  rwa [eq]

/-- Every component is fixed by the transitive set. -/
def stage (h : RandomFragment M) : RandomModel M where
  P := h.forcing
  count := h.count
  base := h.base
  rep := code
  ground := RandomRaw.ground
  raw p := raw p
  pos := RandomRaw.positive
  all := RandomRaw.all
  order p q := order_iff p q
  nat_mem := h.nat_mem
  check_mem := h.check_mem
  id_mem := h.identity
  restrict_mem := h.restrict_mem
  meet_mem := h.meet_mem
  tag_mem := h.tag _ (h.nat_mem 1) _
  choose := h.choose

theorem stage_labels : ∃ L ∈ M, RandomOrdinal.Formula.Labels h.stage L := h.labels

end RandomFragment

namespace RandomModel

variable (A : RandomModel M)

theorem carrier_eq : A.P.carrier = RandomRaw.carrier M := by
  apply ZFSet.ext
  intro z
  rw [RandomRaw.carrier,mem_sep]
  constructor
  · intro hz
    exact ⟨A.P.down A.P.carrier_mem hz,A.rep ⟨z,hz⟩,A.raw ⟨z,hz⟩,A.pos ⟨z,hz⟩⟩
  · rintro ⟨hz,c,rfl,hp⟩
    obtain ⟨p,rfl⟩ := A.all c hz hp
    rw [A.raw]
    exact p.property

theorem order_eq : A.P.orderCode = RandomRaw.order M := by
  apply ZFSet.ext
  intro z
  rw [RandomRaw.order,← A.carrier_eq,mem_pairSep]
  constructor
  · intro hz
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_prod.mp (A.P.order_sub hz)
    exact ⟨p,hp,q,hq,rfl,A.rep ⟨p,hp⟩,A.rep ⟨q,hq⟩,A.raw _,A.raw _,
      (A.order ⟨p,hp⟩ ⟨q,hq⟩).mp hz⟩
  · rintro ⟨p,hp,q,hq,rfl,c,d,hc,hd,h⟩
    rw [Code.raw_injective (hc.trans (A.raw ⟨p,hp⟩).symm),
      Code.raw_injective (hd.trans (A.raw ⟨q,hq⟩).symm)] at h
    exact (A.order ⟨p,hp⟩ ⟨q,hq⟩).mpr h

private theorem forcing_eq {P Q : InternalForcing M} (hc : P.carrier = Q.carrier)
    (ho : P.orderCode = Q.orderCode) : P = Q := by
  cases P
  cases Q
  cases hc
  cases ho
  rfl

private theorem eq_of_forcing (A B : RandomModel M) (h : A.P = B.P) : A = B := by
  obtain ⟨P,_,_,f,_,hf,_,_,_,_,_,_,_,_,_,_⟩ := A
  obtain ⟨Q,_,_,g,_,hg,_,_,_,_,_,_,_,_,_,_⟩ := B
  change P = Q at h
  subst Q
  have he : f = g := funext fun p => Code.raw_injective ((hf p).trans (hg p).symm)
  subst g
  rfl

/-- There is no freedom to change either the internal forcing or the
interpretation of conditions on a fixed ground. -/
theorem unique (B : RandomModel M) : A = B :=
  eq_of_forcing A B (forcing_eq (A.carrier_eq.trans B.carrier_eq.symm)
    (A.order_eq.trans B.order_eq.symm))

theorem eq_stage (h : RandomFragment M) : A = h.stage := A.unique h.stage

end RandomModel
end IU1082
