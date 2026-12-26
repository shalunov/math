import InternalTopology

/-!
Metric inputs to the GCH argument in §16.4.10. All fractions, distances,
balls, and maps are internal to the same set model. A distance is specified
by the positive rational strict upper bounds on its value.
-/

set_option autoImplicit false
set_option warningAsError true

universe u
namespace IU16410

variable {M : ZFCModel.{u}}

/-- Positive rational representatives with numerator and denominator in M's ω. -/
structure Radius (N : ZFCModel.{u}) where
  num : N.obj
  den : N.obj
  numNat : N.mem num N.omega
  denNat : N.mem den N.omega
  numPos : num ≠ N.empty
  denPos : den ≠ N.empty

namespace Radius

/-- Comparison by cross multiplication of finite cardinals. -/
def le (q r : Radius M) : Prop :=
  ∃ a b, M.Product q.num r.den a ∧ M.Product r.num q.den b ∧ M.AtMost a b

/-- The unreduced sum, using disjoint union for the numerator. -/
def sum (q r s : Radius M) : Prop :=
  ∃ a b c d, M.Product q.num r.den a ∧ M.Product r.num q.den b ∧
    (∀ z, M.mem z c ↔ (∃ x, M.mem x a ∧ z = M.ordered M.empty x) ∨
      (∃ x, M.mem x b ∧ z = M.ordered M.one x)) ∧
    M.Product q.den r.den d ∧ M.Equinum c s.num ∧ M.Equinum d s.den

def small (q : Radius M) (d x y : M.obj) : Prop :=
  M.atPair d (M.ordered x y) (M.ordered q.num q.den)

end Radius

/-- The rational tests of an internal bi-invariant metric. The positive
separation clause says d(x,y) ≥ 2q for some q > 0 whenever x ≠ y.
The open balls are also enumerated internally for each center. -/
structure BiMetric (G : GroupCode M) (t d : M.obj) : Prop where
  topology : GroupTopology G t
  finite : ∀ x y, M.mem x G.carrier → M.mem y G.carrier → ∃ q : Radius M, q.small d x y
  upper : ∀ x y, M.mem x G.carrier → M.mem y G.carrier →
    ∀ q r : Radius M, q.le r → q.small d x y → r.small d x y
  rounded : ∀ x y, M.mem x G.carrier → M.mem y G.carrier →
    ∀ q : Radius M, q.small d x y → ∃ r : Radius M, r.le q ∧ ¬q.le r ∧ r.small d x y
  diag : ∀ x, M.mem x G.carrier → ∀ q : Radius M, q.small d x x
  separates : ∀ x y, M.mem x G.carrier → M.mem y G.carrier → x ≠ y →
    ∃ q r : Radius M, q.sum q r ∧ ¬r.small d x y
  symm : ∀ x y, M.mem x G.carrier → M.mem y G.carrier →
    ∀ q : Radius M, q.small d x y → q.small d y x
  triangle : ∀ x y z, M.mem x G.carrier → M.mem y G.carrier → M.mem z G.carrier →
    ∀ q r s : Radius M, q.sum r s → q.small d x y → r.small d y z → s.small d x z
  left : ∀ a x y, M.mem a G.carrier → M.mem x G.carrier → M.mem y G.carrier →
    ∀ q : Radius M, q.small d x y ↔ q.small d (G.prod a x) (G.prod a y)
  right : ∀ a x y, M.mem a G.carrier → M.mem x G.carrier → M.mem y G.carrier →
    ∀ q : Radius M, q.small d x y ↔ q.small d (G.prod x a) (G.prod y a)
  balls : ∀ x, M.mem x G.carrier → ∃ R, ∀ q : Radius M, ∃ i V,
    M.mem i M.omega ∧ M.mem V t ∧
    (∀ y, M.mem y V ↔ M.mem y G.carrier ∧ q.small d x y) ∧
    ∀ y, M.mem y V ↔ M.atPair R y i
  basis : ∀ x, M.mem x G.carrier → ∀ U, M.mem U t → M.mem x U →
    ∃ q : Radius M, ∀ y, M.mem y G.carrier → q.small d x y → M.mem y U

private theorem prod_mem (G : GroupCode M) {x y : M.obj}
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) : M.mem (G.prod x y) G.carrier := by
  obtain ⟨X, hp, hmul⟩ := G.binary
  exact (hmul.2 _ ((hp _).mpr ⟨x, y, hx, hy, rfl⟩)).1

namespace BiMetric
variable {G H : GroupCode M} {s t d e f : M.obj}

theorem openBall (hd : BiMetric G s d) (q : Radius M) {x : M.obj} (hx : M.mem x G.carrier) :
    ∃ U, M.mem U s ∧ M.mem x U ∧ ∀ y, M.mem y U ↔ M.mem y G.carrier ∧ q.small d x y := by
  obtain ⟨_, h⟩ := hd.balls x hx
  obtain ⟨_, U, _, hu, hball, _⟩ := h q
  exact ⟨U, hu, (hball x).mpr ⟨hx, hd.diag x hx q⟩, hball⟩

theorem sin (hd : BiMetric G s d) : MetrizableSIN G s := by
  refine ⟨hd.topology, ?_, ?_, ?_⟩
  · intro x y hx hy hne
    obtain ⟨q, r, hsum, hnot⟩ := hd.separates x y hx hy hne
    obtain ⟨U, hu, hux, hu'⟩ := hd.openBall q hx
    obtain ⟨V, hv, hvy, hv'⟩ := hd.openBall q hy
    refine ⟨U, V, hu, hv, hux, hvy, ?_⟩
    intro z hzu hzv
    obtain ⟨hz, hxz⟩ := (hu' z).mp hzu
    have hyz := ((hv' z).mp hzv).2
    exact hnot (hd.triangle x z y hx hz hy q q r hsum hxz (hd.symm y z hy hz q hyz))
  · intro x hx
    obtain ⟨R, hR⟩ := hd.balls x hx
    refine ⟨R, ?_⟩
    intro U hu hux
    obtain ⟨q, hq⟩ := hd.basis x hx U hu hux
    obtain ⟨i, V, hi, hv, hball, hsec⟩ := hR q
    exact ⟨i, V, hi, hv, (hball x).mpr ⟨hx, hd.diag x hx q⟩,
      fun y hy => hq y ((hball y).mp hy).1 ((hball y).mp hy).2, hsec⟩
  · intro U hu hue
    obtain ⟨q, hq⟩ := hd.basis _ G.unit_mem U hu hue
    obtain ⟨V, hv, hve, hball⟩ := hd.openBall q G.unit_mem
    refine ⟨V, hv, hve, fun y hy => hq y ((hball y).mp hy).1 ((hball y).mp hy).2, ?_⟩
    intro g x hg hx
    obtain ⟨hxc, hsmall⟩ := (hball x).mp hx
    have hinv : M.mem (G.inverse g) G.carrier := (G.unary.2 g hg).1
    have h := (hd.right (G.inverse g) _ _ hinv (prod_mem G hg G.unit_mem)
      (prod_mem G hg hxc) q).mp ((hd.left g _ _ hg G.unit_mem hxc q).mp hsmall)
    have he : G.prod (G.prod g G.id) (G.inverse g) = G.id := by
      unfold GroupCode.prod GroupCode.inverse
      rw [(G.unit_law g hg).2, (G.inv_law g hg).2]
    rw [he] at h
    exact (hball _).mpr ⟨prod_mem G (prod_mem G hg hxc) hinv, h⟩

/-- Preservation and reflection of every positive rational test determine
both the kernel and the induced topology. -/
theorem topEmbedding (hd : BiMetric G s d) (he : BiMetric H t e) (hf : Hom G H f)
    (his : ∀ x y, M.mem x G.carrier → M.mem y G.carrier →
      ∀ q : Radius M, q.small d x y ↔ q.small e (M.app f x) (M.app f y)) :
    TopEmbedding G H s t f := by
  have hmap (x) (hx : M.mem x G.carrier) := (hf.1.2 x hx).1
  refine ⟨⟨hf, ?_⟩, ?_, ?_⟩
  · intro x y hx hy hxy
    apply Classical.byContradiction
    intro hne
    obtain ⟨_, r, _, hnot⟩ := hd.separates x y hx hy hne
    apply hnot
    apply (his x y hx hy r).mpr
    rw [hxy]
    exact he.diag _ (hmap y hy) r
  · intro V hv x hx hxv
    obtain ⟨q, hq⟩ := he.basis _ (hmap x hx) V hv hxv
    obtain ⟨U, hu, hux, hu'⟩ := hd.openBall q hx
    refine ⟨U, hu, hux, ?_⟩
    intro y hyu
    obtain ⟨hy, hsmall⟩ := (hu' y).mp hyu
    exact hq _ (hmap y hy) ((his x y hx hy q).mp hsmall)
  · intro U hu x hx hxu
    obtain ⟨q, hq⟩ := hd.basis _ hx U hu hxu
    obtain ⟨V, hv, hvx, hv'⟩ := he.openBall q (hmap x hx)
    refine ⟨V, hv, hvx, ?_⟩
    intro y hy hyv
    exact hq y hy ((his x y hx hy q).mpr ((hv' _).mp hyv).2)

end BiMetric

/-- These are the *internal* producer obligations in the ground model.
The first is bi-invariant metrization. The second is metric universality
at every uncountable weight, using genuine isometries. The third is the
general cardinality computation for spaces of an exact uncountable weight
closed under countable powers. -/
structure MetricSources (N : ZFCModel.{u}) : Prop where
  metrize : ∀ (G : GroupCode N) (s : N.obj), MetrizableSIN G s → ∃ d, BiMetric G s d
  isometricHost : ∀ k, N.InfiniteCard k → N.mem N.omega k →
    ∃ H : GroupCode N, ∃ t e, BiMetric H t e ∧ WeightEq H t k ∧
      ∀ G : GroupCode N, ∀ s d, BiMetric G s d → WeightLE G s k →
        ∃ f, Hom G H f ∧ ∀ x y, N.mem x G.carrier → N.mem y G.carrier →
          ∀ q : Radius N, q.small d x y ↔ q.small e (N.app f x) (N.app f y)
  size : ∀ (G : GroupCode N) (s d k : N.obj), BiMetric G s d →
    N.InfiniteCard k → N.mem N.omega k → N.CountablePower k → WeightEq G s k →
    N.Equinum G.carrier k

/-- The same host suffices for both positive claims. -/
theorem positive_both (src : MetricSources M) {k : M.obj} (hk : M.InfiniteCard k)
    (hu : M.mem M.omega k) (hc : M.CountablePower k) :
    UniversalAbstract M k ∧ UniversalSIN M k := by
  obtain ⟨H, t, e, he, hw, hall⟩ := src.isometricHost k hk hu
  have universal (G : GroupCode M) (s : M.obj) (hg : MetrizableSIN G s)
      (hgs : WeightLE G s k) : ∃ f, TopEmbedding G H s t f := by
    obtain ⟨d, hd⟩ := src.metrize G s hg
    obtain ⟨f, hf, hi⟩ := hall G s d hd hgs
    exact ⟨f, hd.topEmbedding he hf hi⟩
  refine ⟨⟨H, src.size H t e k he hk hu hc hw, ?_⟩, H, t, he.sin, hw, universal⟩
  intro G hG
  obtain ⟨f, hf⟩ := universal G _ (discreteSIN G) (discreteWeightLE G hG)
  exact ⟨f, hf.1⟩

end IU16410

#print axioms IU16410.BiMetric.sin
#print axioms IU16410.BiMetric.topEmbedding
#print axioms IU16410.positive_both
