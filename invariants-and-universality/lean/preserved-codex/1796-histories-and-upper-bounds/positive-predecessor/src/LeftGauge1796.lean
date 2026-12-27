import LeftBalls1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

structure LeftGauge (t d : M.obj) : Prop where
  top : GroupTopology G t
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
  balls : ∀ x, M.mem x G.carrier → ∀ q : Radius M,
    ∃ U, M.mem U t ∧ ∀ y, M.mem y U ↔ M.mem y G.carrier ∧ q.small d x y
  basis : ∀ x, M.mem x G.carrier → ∀ U, M.mem U t → M.mem x U →
    ∃ q : Radius M, ∀ y, M.mem y G.carrier → q.small d x y → M.mem y U

theorem metrize (a : Metrizable G t) : ∃ d, LeftGauge G t d := by
  obtain ⟨b,B⟩ := left_basis G a
  obtain ⟨p,D⟩ := dyadic_denominators (M := M)
  obtain ⟨d,read⟩ := symmetric_word_cut_graph G b p
  have inside := @small_inside M G t b p d a.toGroupTopology B D read
  refine ⟨d,a.toGroupTopology,?_,?_,?_,?_,?_,?_,?_,?_,
    fun _ hx q => balls_open G a.toGroupTopology B D read hx q,?_⟩
  · intro x y hx hy
    have short {z} (hz : M.mem z G.carrier) :=
      one_edge G B D M.laws.infinity.1.1 hz (B.initial.symm ▸ hz) (finite_bound D)
    exact (read _ _ hx hy _).mpr ⟨short (product_mem G (inverse_mem G hx) hy),
      short (product_mem G (inverse_mem G hy) hx)⟩
  · intro x y hx hy q r le h
    exact (read _ _ hx hy r).mpr (symmetric_word_cut_upper G q r le ((read _ _ hx hy q).mp h))
  · intro x y hx hy q h
    obtain ⟨r,le,lt,p⟩ := symmetric_word_cut_rounded G q ((read _ _ hx hy q).mp h)
    exact ⟨r,le,lt,(read _ _ hx hy r).mpr p⟩
  · intro x hx q
    have eq : difference G x x = G.id := (G.inv_law _ hx).1
    apply (read _ _ hx hx q).mpr
    unfold SymWordCut
    rw [eq]
    exact ⟨word_cut_identity G b p q,word_cut_identity G b p q⟩
  · intro x y hx hy ne
    obtain ⟨U,V,hu,_,xu,yv,dis⟩ := a.hausdorff _ _ hx hy ne
    obtain ⟨i,hi,sub⟩ := inside hx hu xu
    let q := dyadicRadius D _ (M.laws.infinity.1.2 _ hi)
    obtain ⟨r,sum⟩ := radius_sum_exists q q
    refine ⟨q,r,sum,fun hr => dis y (sub _ hy ?_) yv⟩
    exact (read _ _ hx hy _).mpr (symmetric_word_cut_upper G r _ (dyadic_sum_le_prev D hi r sum)
      ((read _ _ hx hy _).mp hr))
  · intro x y hx hy q h
    exact (read _ _ hy hx _).mpr (And.symm ((read _ _ hx hy q).mp h))
  · intro x y z hx hy hz q r s sum h j
    exact (read _ _ hx hz _).mpr (left_triangle G hx hy hz sum
      ((read _ _ hx hy _).mp h) ((read _ _ hy hz _).mp j))
  · intro w x y hw hx hy q
    rw [read _ _ hx hy q,read _ _ (product_mem G hw hx) (product_mem G hw hy) q]
    unfold SymWordCut
    rw [difference_left G hw hx hy,difference_left G hw hy hx]
  · intro x hx U hu xu
    obtain ⟨i,hi,sub⟩ := inside hx hu xu
    exact ⟨dyadicRadius D i hi,sub⟩

def turn (a x : M.obj) := G.prod (G.prod (G.inverse a) x) a

theorem turn_mem {a x : M.obj} (ha : M.mem a G.carrier) (hx : M.mem x G.carrier) :
    M.mem (turn G a x) G.carrier := product_mem G (product_mem G (inverse_mem G ha) hx) ha

theorem conjugacy {d a : M.obj} (g : LeftGauge G t d) (ha : M.mem a G.carrier)
    (q : Radius M) : ∃ r : Radius M, ∀ x, M.mem x G.carrier → r.small d G.id x →
      q.small d G.id (turn G a x) := by
  obtain ⟨U,hu,c⟩ := g.balls _ G.unit_mem q
  have unit := (c _).mpr ⟨G.unit_mem,g.diag _ G.unit_mem q⟩
  have e : G.prod (G.inverse a) a = G.id := (G.inv_law _ ha).1
  have j := inverse_mem G ha
  obtain ⟨V,W,hv,_,iv,aw,m⟩ := g.top.mul _ _ j ha _ hu (e.symm ▸ unit)
  have ie : G.prod (G.inverse a) G.id = G.inverse a := (G.unit_law _ j).2
  obtain ⟨L,R,_,hr,il,er,n⟩ := g.top.mul _ _ j G.unit_mem _ hv (ie.symm ▸ iv)
  obtain ⟨r,sub⟩ := g.basis _ G.unit_mem R hr er
  exact ⟨r,fun x hx hit => ((c _).mp (m _ _ (n _ _ il (sub x hx hit)) aw)).2⟩

end IU1796.Ground
