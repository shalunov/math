import ProductConjugacy1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

/-- The tests to be retained by the model-theoretic step. -/
structure GaugeCore (d : M.obj) : Prop where
  bounded : ∀ x y, M.mem x G.carrier → M.mem y G.carrier → (twoRadius M).small d x y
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
  control : ∀ a, M.mem a G.carrier → ∀ q : Radius M, ∃ p : Radius M,
    ∀ x, M.mem x G.carrier → p.small d G.id x → q.small d G.id (turn G a x)

variable {Z Q d : M.obj}
theorem sup_core (L : Family M k Q Z) (h : Fractions M Q) (R : Restricted G k Z)
    (D : SupGraph G Z d) : GaugeCore G d := by
  have val {x} (hx : M.mem x G.carrier) {H : GroupCode M} {r} (hz : M.mem (diagram H r) Z) :=
    ((R.sections _).mp hx).2.1 H r hz
  refine ⟨?_,?_,fun _ _ hx hy => sup_round G h L R D hx hy,?_,?_,?_,?_,?_,
    fun _ ha => sup_conjugacy G h L R D ha⟩
  · intro x y hx hy
    apply (D _ _ hx hy _).mpr
    intro H r hz
    obtain ⟨_,g⟩ := factor H L hz
    exact g.gauge.bounded _ _ (val hx hz) (val hy hz)
  · intro x y hx hy q r le cut
    apply (D _ _ hx hy _).mpr
    intro H b hz
    obtain ⟨_,g⟩ := factor H L hz
    exact g.gauge.upper _ _ (val hx hz) (val hy hz) q r le ((D _ _ hx hy _).mp cut _ _ hz)
  · intro x hx q
    apply (D _ _ hx hx _).mpr
    intro H r hz
    obtain ⟨_,g⟩ := factor H L hz
    exact g.gauge.diag _ (val hx hz) q
  · intro x y hx hy ne
    apply Classical.byContradiction
    intro no
    apply ne
    apply section_ext L R.sections hx hy
    intro H b hz
    apply Classical.byContradiction
    intro diff
    obtain ⟨_,g⟩ := factor H L hz
    obtain ⟨q,r,sum,bad⟩ := g.gauge.separates _ _ (val hx hz) (val hy hz) diff
    exact no ⟨q,r,sum,fun hit => bad ((D _ _ hx hy _).mp hit _ _ hz)⟩
  · intro x y hx hy q cut
    apply (D _ _ hy hx _).mpr
    intro H b hz
    obtain ⟨_,g⟩ := factor H L hz
    exact g.gauge.symm _ _ (val hx hz) (val hy hz) q ((D _ _ hx hy _).mp cut _ _ hz)
  · intro x y z hx hy hz q r s sum a b
    apply (D _ _ hx hz _).mpr
    intro H v j
    obtain ⟨_,g⟩ := factor H L j
    exact g.gauge.triangle _ _ _ (val hx j) (val hy j) (val hz j) q r s sum
      ((D _ _ hx hy _).mp a _ _ j) ((D _ _ hy hz _).mp b _ _ j)
  · intro a x y ha hx hy q
    rw [D _ _ hx hy q,D _ _ (product_mem G ha hx) (product_mem G ha hy) q]
    apply forall_congr'
    intro H
    apply forall_congr'
    intro b
    apply forall_congr'
    intro j
    obtain ⟨_,g⟩ := factor H L j
    rw [R.product _ _ ha hx _ _ j,R.product _ _ ha hy _ _ j]
    exact g.gauge.left _ _ _ (val ha j) (val hx j) (val hy j) q

theorem axis_isometry {H : GroupCode M} {b f : M.obj} (L : Family M k Q Z)
    (z : M.mem (diagram H b) Z) (D : SupGraph G Z d) (a : Axis G H Z b f)
    {x y} (hx : M.mem x H.carrier) (hy : M.mem y H.carrier) (q : Radius M) :
    q.small d (M.app f x) (M.app f y) ↔ q.small b x y := by
  rw [D _ _ (a.embedding.1.1.2 _ hx).1 (a.embedding.1.1.2 _ hy).1 q]
  constructor
  · intro h
    have atZ := h _ _ z
    rwa [a.here _ hx,a.here _ hy] at atZ
  · intro h J u j
    by_cases e : diagram J u = diagram H b
    · obtain ⟨rfl,rfl⟩ := same_diagram J e
      rw [a.here _ hx,a.here _ hy]
      exact h
    · obtain ⟨_,g⟩ := factor J L j
      rw [a.away _ hx _ _ j e,a.away _ hy _ _ j e]
      exact g.gauge.diag _ J.unit_mem q

end IU1796.Ground
