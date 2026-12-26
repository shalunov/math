import IU1083Ideal
import IU1083Cardinal
import IU1083ZFC

/-!
The remaining bridge is separated from Cohen forcing. These are uniform
semantic operations on a single countable transitive set. There is no
Cohen extension, random stage, real-name reader, or comparison of models
among the hypotheses. The extension-side clause for random forcing is
the elementary closure used by the imported §10.8.2.
-/
noncomputable section
namespace IU1083

open IU1082 IUActualGroundForcing ZFSet MeasureTheory PiNat
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical

variable {M N : Z} {c d : Cantor}

open RandomOrdinal.Formula

structure Arithmetic (M : Z) : Prop where
  models : ModelsGround M
  words_mem : words ∈ M
  order_mem : order ∈ M
  product_mem : squareOrder ∈ M
  decisions : ∀ T ∈ M, IU1083.test T ∈ M
  interleave : ∀ D ∈ M, woven D ∈ M
  compute : Calc M
  ordinal : Size.Arithmetic M
  flatten : ∀ C ∈ M, ∀ O ∈ M, ∀ τ ∈ M, FO.unionName C O τ ∈ M
  pairs : ∀ C ∈ M, ∀ X ∈ M, ∀ a ∈ M, ∀ J ∈ M, ∀ F ∈ M, FO.codedPairs C X a J F ∈ M
  identity : graph nat ∈ M
  step : ∀ a ∈ M, ∀ b ∈ M, graph (fun n => if n = 0 then a else b) ∈ M
  tag : ∀ a ∈ M, ∀ s, graph s ∈ M → graph (fun n => pair a (s n)) ∈ M
  restrict : RandomRaw.Restrict M
  pools : ∀ C ∈ M, ∀ O ∈ M, ∀ L ∈ M, ∀ D ∈ M, ∀ e ∈ M, RandomRaw.pool C O L D e ∈ M
  matrix : RandomRaw.MatrixChoice M
  first : ∃ a, FirstUncountable M a
  coding : Counted.Coding M
  decide : ∀ C ∈ M, ∀ O ∈ M, ∀ a ∈ M, ∀ τ ∈ M, ∀ x ∈ M, ∀ i ∈ M,
    DecisionFormula.Separate M C (decision M C O a τ x i)
  entry : ∀ C ∈ M, ∀ O ∈ M, ∀ D ∈ M, ∀ a ∈ M, ∀ τ ∈ M,
    DecisionFormula.Separate M (prod a ZFSet.omega)
      (RandomOrdinal.Formula.entry M C O ZFSet.omega D a τ)

structure Analysis (M : Z) : Prop where
  codes : Codes M
  traces : TraceFragment M
  symmetry : Symmetry M
  positive : Price.carrier M ∈ M
  compare : Price.relation M ∈ M
  table : ∃ L ∈ M, Price.table M L
  extension_ops : ∀ P : InternalForcing M, P.carrier = Price.carrier M →
    P.orderCode = Price.relation M → ∀ G, Generic P G →
      FiniteFragment (extension P G) ∧ Counted.Recursion (extension P G)

/-- A uniform open obligation, quantified before and independently of
any ground, filter or extension. See FO.finite_iff for its finite meaning. -/
def Realization : Prop :=
  ∀ᶠ (M : Z) in FO.finiteZFC, Countable (↥M) → Arithmetic M ∧ Analysis M

structure Data (M : Z) : Prop where
  basic : FO.Basic M
  count : Countable (↥M)
  ar : Arithmetic M
  an : Analysis M

namespace Data

variable (H : Data M)

include H
theorem base : Base M :=
  ⟨H.basic.trans,H.ar.models,H.count,H.ar.words_mem,H.ar.order_mem⟩

theorem operations : FO.Operations H.base where
  move := H.an.symmetry.move H.base.P
  tags := by
    have eq : tagGraph H.base.P id = diagonal words := by
      apply ZFSet.ext
      intro z
      constructor
      · intro hz
        obtain ⟨p,rfl⟩ := mem_range.mp hz
        obtain ⟨s,rfl⟩ := nodes p
        exact mem_sep.mpr ⟨mem_range.mpr ⟨Encodable.encode s,rfl⟩,_,tag_mem s,rfl⟩
      · intro hz
        obtain ⟨_,x,hx,rfl⟩ := mem_sep.mp hz
        exact mem_range.mpr ⟨⟨x,hx⟩,rfl⟩
    rw [eq]
    exact H.ar.ordinal.diag _ H.ar.words_mem
  flatten := H.ar.flatten
  pairs := H.ar.pairs

theorem neg (a : Code) (ha : a.raw ∈ M) : a.neg.raw ∈ M :=
  (H.ar.models.checkFragment H.base.P).pair (H.base.P.down H.basic.infinity (nat_omega 0)) ha

theorem meet (a b : Code) (ha : a.raw ∈ M) (hb : b.raw ∈ M) : (a.meet b).raw ∈ M := by
  apply H.neg
  have h := H.ar.step _ (H.neg a ha) _ (H.neg b hb)
  apply (H.ar.models.checkFragment H.base.P).pair (H.base.P.down H.basic.infinity (nat_omega 1))
  simpa only [apply_ite Code.raw] using h

theorem ground : RandomFragment M where
  count := H.count
  transitive := H.basic.trans
  models := H.ar.models
  positive := Price.carrier_eq H.an.codes ▸ H.an.positive
  order := Price.relation_eq H.an.codes H.meet H.neg ▸ H.an.compare
  labels := by
    obtain ⟨L,hL,k⟩ := H.an.table
    exact ⟨L,hL,Price.labels H.an.codes H.meet k⟩
  infinity := H.basic.infinity
  identity := H.ar.identity
  step := H.ar.step
  tag := H.ar.tag
  restrict := H.ar.restrict
  pools := H.ar.pools
  choice := H.ar.matrix

theorem ctm : CTM M where
  toRandomFragment := H.ground
  symmetry := H.an.symmetry
  omega_one := H.ar.first
  coding := H.ar.coding
  sepDecision := H.ar.decide _ H.ground.positive _ H.ground.order
  sepEntry := H.ar.entry _ H.ground.positive _ H.ground.order
  forcing := H.an.extension_ops H.ground.forcing (Price.carrier_eq H.an.codes).symm
    (Price.relation_eq H.an.codes H.meet H.neg).symm

theorem agreement : Price.Agreement M := Price.agree H.ctm H.an.codes H.an.traces

theorem count_ext (G : Set H.base.P.Conditions) : Countable (↥(extension H.base.P G)) := by
  let := H.count
  apply Set.countable_coe_iff.mpr
  exact (Set.countable_range fun x : ↥M => val H.base.P G x.val).mono fun z hz => by
    obtain ⟨u,hu,_,rfl⟩ := (mem_extension ..).mp hz
    exact ⟨⟨u,hu⟩,rfl⟩

theorem ccc (S : Z) (hS : S ∈ M) (k : S ⊆ H.base.P.carrier) : Counted M S :=
  IU1083.ccc S k (H.ar.ordinal.diag _ hS)

end Data

/-- The generic stages are produced by finite-fragment preservation.
The second application uses the same finite realization premise. -/
def next (M : Z) := ∀ H : Data M, ∀ c, Cohen M c → Data (H.base.ext c)

theorem transfer {P : Z → Prop} (h : ∀ᶠ (M : Z) in FO.finiteZFC, Countable (↥M) → P M) :
    ∀ᶠ (M : Z) in FO.finiteZFC, ∀ H : Data M, ∀ c, Cohen M c → P (H.base.ext c) := by
  filter_upwards [FO.survive h] with M t H c hc
  exact t H.base H.operations _ (hc.generic H.base) (H.count_ext _)

theorem prepare (R : Realization) :
    ∀ᶠ (M : Z) in FO.finiteZFC, Countable (↥M) → Data M ∧ next M ∧
      (∀ H : Data M, ∀ c, Cohen M c → next (H.base.ext c)) := by
  have t : ∀ᶠ (M : Z) in FO.finiteZFC, Countable (↥M) → Data M := by
    filter_upwards [FO.basic,R] with M b r h
    exact ⟨b,h,(r h).1,(r h).2⟩
  have h : ∀ᶠ (M : Z) in FO.finiteZFC, next M := transfer t
  filter_upwards [t,h,transfer (P := next) (h.mono fun _ u _ => u)] with M a b d hm
  exact ⟨a hm,b,d⟩

end IU1083
