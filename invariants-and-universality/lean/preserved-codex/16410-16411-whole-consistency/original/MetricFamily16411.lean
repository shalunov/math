import LargePower16411
import SINMetrization16410

/-! The same small internal graph gives metric factors refining the
topology at every point. Its balls below are genuine rational tests. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace IU16411.Top
open IU16410 ZFCModel SINMetric
variable {M : ZFCModel.{0}} {G H : GroupCode M} {s : M.obj}

/-- Both directions of generation by pseudometrics pulled back from the
entries of a single internal family. Each kernel is exactly the relation
of zero distance, on all pairs in the original group. -/
theorem metric_family (h : HausdorffSIN G s) (w : WeightLE G s M.K) :
    ∃ L : HostList M, M.AtMost L.index M.K ∧
      (∀ i, M.mem i L.index → ∃ t d, BiMetric (L.entry i) t d ∧ WeightLE (L.entry i) t M.K) ∧
      ∀ U, M.mem U s ↔ M.sub U G.carrier ∧ ∀ x, M.mem x U →
        ∃ i, M.mem i L.index ∧ ∃ t d f D, BiMetric (L.entry i) t d ∧
          WeightLE (L.entry i) t M.K ∧ Hom G (L.entry i) f ∧
          ContinuousOn M G.carrier s t f ∧ Pseudometric G s D ∧
          (∀ a b, M.mem a G.carrier → M.mem b G.carrier → ∀ r : Radius M,
            r.small D a b ↔ r.small d (M.app f a) (M.app f b)) ∧
          (∀ a b, M.mem a G.carrier → M.mem b G.carrier →
            ((∀ r : Radius M, r.small D a b) ↔ M.app f a = M.app f b)) ∧
          ∃ r : Radius M, ∀ y, M.mem y G.carrier → r.small D x y → M.mem y U := by
  obtain ⟨L,size,each,ref⟩ := factors M G s h w
  refine ⟨L,size,?_,?_⟩
  · intro i hi
    obtain ⟨t,ht,v⟩ := each i hi
    obtain ⟨d,hd⟩ := original_sin_metrization _ _ ht
    exact ⟨t,d,hd,v⟩
  intro U
  constructor
  · intro hu
    refine ⟨h.subsets _ hu,?_⟩
    intro x xu
    have hx := h.subsets _ hu _ xu
    have ex : M.mem (G.prod x G.id) U := by
      rw [GroupCode.prod,(G.unit_law x hx).2]
      exact xu
    obtain ⟨_,B,_,hb,p,e,small⟩ := h.mul x _ hx G.unit_mem U hu ex
    obtain ⟨i,hi,t,f,V,ht,v,hf,c,o,z,b⟩ := ref B hb e
    obtain ⟨d,hd⟩ := original_sin_metrization _ _ ht
    obtain ⟨D,pseudo,test,ker⟩ := pullback h.toGroupTopology hf c hd
    obtain ⟨r,k⟩ := hd.basis _ (L.entry i).unit_mem _ o z
    refine ⟨i,hi,t,d,f,D,hd,v,hf,c,pseudo,test,ker,r,?_⟩
    intro y hy a
    have ix : M.mem (G.inverse x) G.carrier := (G.unary.2 _ hx).1
    have xy := closed G ix hy
    have eq : G.prod x (G.prod (G.inverse x) y) = y := by
      unfold GroupCode.prod
      rw [← G.assoc _ _ _ hx ix hy,GroupCode.inverse,(G.inv_law _ hx).2,(G.unit_law _ hy).1]
    have rxy := (pseudo.left x _ _ hx G.unit_mem xy r).mpr (by
      rw [eq]
      unfold GroupCode.prod
      rw [(G.unit_law x hx).2]
      exact a)
    have pull := (test _ _ G.unit_mem xy r).mp rxy
    rw [hf.2.1] at pull
    exact eq ▸ small _ _ p (b _ xy (k _ (hf.1.2 _ xy).1 pull))
  · rintro ⟨sub,k⟩
    apply locally_open h.toGroupTopology
    intro x xu
    obtain ⟨_,_,_,_,_,_,_,_,_,_,D,_,_,r,b⟩ := k x xu
    obtain ⟨V,o,v⟩ := D.balls _ (sub _ xu) r
    exact ⟨V,o,(v x).mpr ⟨sub _ xu,D.diag _ (sub _ xu) r⟩,
      fun y hy => b y ((v y).mp hy).1 ((v y).mp hy).2⟩

/-- An actual internal metric image separates each pair of distinct
points. The list and its bound are independent of the two points. -/
theorem separating_metric_family (h : HausdorffSIN G s) (w : WeightLE G s M.K) :
    ∃ L : HostList M, M.AtMost L.index M.K ∧
      (∀ i, M.mem i L.index → ∃ t d, BiMetric (L.entry i) t d ∧ WeightLE (L.entry i) t M.K) ∧
      ∀ x y, M.mem x G.carrier → M.mem y G.carrier → x ≠ y →
        ∃ i, M.mem i L.index ∧ ∃ t d f, BiMetric (L.entry i) t d ∧
          WeightLE (L.entry i) t M.K ∧ Hom G (L.entry i) f ∧
          ContinuousOn M G.carrier s t f ∧ M.app f x ≠ M.app f y := by
  obtain ⟨L,size,met,base⟩ := metric_family h w
  refine ⟨L,size,met,?_⟩
  intro x y hx hy ne
  obtain ⟨U,_,hu,_,xu,yv,disj⟩ := h.hausdorff x y hx hy ne
  obtain ⟨i,hi,t,d,f,_,bi,v,hf,c,_,_,ker,r,b⟩ := ((base U).mp hu).2 x xu
  exact ⟨i,hi,t,d,f,bi,v,hf,c,fun e => disj y (b y hy ((ker x y hx hy).mpr e r)) yv⟩

end IU16411.Top
