import IU11122BinaryEndpoints

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ : V.obj} {A₀ B₀ C₀ D₀ M₀ N₀ : N V}

/-- Convention (a/D, (a+1)/D]. The rightmost cell contains 1.
The leftmost omits 0, whose code is treated separately. -/
def Cell (V : ZFCModel.{0}) (S : V.obj) (a D : N V) (e : V.obj) :=
  ∀ y, V.mem y e ↔ V.mem y S ∧ V.mem (plusQ a D) y ∧ ¬ V.mem (plusQ (a+1) D) y

theorem realize_observed {P : V.obj → Prop} (sig : Sigma V.toSets S c) (h : Observed V S c P) :
    ∃ e, V.mem e c ∧ ∀ y, V.mem y e ↔ V.mem y S ∧ P y := by
  obtain ⟨e,m,k⟩ := h
  have sub := (V.laws.power_spec _ _).mp (sig.1 e m)
  exact ⟨e,m,fun y => ⟨fun p => ⟨sub _ p,(k y (sub _ p)).mp p⟩,
    fun p => (k y p.1).mpr p.2⟩⟩

theorem cell_event (rc : Rays V S c) (a D : N V) : ∃ e, V.mem e c ∧ Cell V S a D e :=
  realize_observed rc.1 (obs_and rc.1 (obs_ray rc _) (obs_not rc.1 (obs_ray rc _)))

theorem cell_test (ev : BinaryEval V x d S F) (mu : V.mem u x)
    {a n : N V} (ce : Cell V S a (ev.dy.width n) e) :
    V.mem (V.app F u) e ↔
      (PrefixValue V u n a ∧ ¬ Tail V u n.val false) ∨ TailCode V x n (a+1) false u := by
  obtain ⟨f,hf,lim⟩ := ev.reads _ mu
  unfold TailCode
  rw [ce _,and_iff_right (ev.graph.2 _ mu).1,and_iff_right mu,prefix_ray ev.dy hf lim n a,
    prefix_ray ev.dy hf lim n (a+1),prefix_value_iff hf,prefix_value_iff hf]
  generalize digitNum hf n = k
  have l := plus_incr a N.one_pos
  rcases lt_trichotomy a k with h|rfl|h
  · rcases (step_le.mpr h).eq_or_lt with rfl|g
    · simp [l,l.ne,l.ne']
    simp [g,g.ne',h.ne']
  · simp [l.not_gt,l.ne,l.ne']
  simp [h.not_gt,h.ne,h.ne',(h.trans l).ne]

theorem prefix_mismatch {n a : N V} (hv : PrefixValue V v n a) :
    ¬ PrefixValue V v n (a+1) := by
  obtain ⟨_,hf,h⟩ := hv
  exact fun m => (plus_incr a N.one_pos).ne (h.symm.trans ((prefix_value_iff hf _ _).mp m))

theorem cell_delta (ev : BinaryEval V x d S F) {a n : N V} (hu : PrefixValue V u n a) (ce : Cell V S a (ev.dy.width n) e)
    (pre : Pre V.toSets x F e t) (br : Branch V x u n.val r) (v : V.obj) :
    (V.mem v r ∧ ¬ V.mem v t ↔ TailCode V x n a false v) ∧
    (V.mem v t ∧ ¬ V.mem v r ↔ TailCode V x n (a+1) false v) := by
  rw [pre v,br v]
  by_cases mv : V.mem v x
  · obtain ⟨_,hf,he⟩ := hu
    obtain ⟨_,hg⟩ := binary_run V v
    have same : Match2 V v u n.val ↔ PrefixValue V v n a := by
      rw [prefix_iff hg hf,he,prefix_value_iff hg]
    rw [cell_test ev mv ce,same]
    have dis : PrefixValue V v n a → ¬ PrefixValue V v n (a+1) := prefix_mismatch
    unfold TailCode
    by_cases h : PrefixValue V v n a
    · simp [mv,h,dis h]
    simp [mv,h]
  unfold TailCode
  simp [mv]

end
end IU11122
