import IUCore

/-!
# Random points meet ground dense sets

For each row of any ground relation choose a witness for each strict dyadic
majority test. The union dominates every member of the row modulo null
sets. At every random point this gives pointwise equivalence, even when the
original row is uncountable internally.
-/
noncomputable section
namespace IU1082
open IUActualGroundForcing ZFSet MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical

variable {M : ZFSet.{0}} {x : Cantor}

namespace RandomModel

variable (A : RandomModel M)

include A in
theorem second {a b : ZFSet.{0}} (h : pair a b ∈ M) : b ∈ M :=
  A.P.down (A.P.down h (mem_insert_of_mem _ (mem_singleton.mpr rfl)))
    (mem_insert_of_mem _ (mem_singleton.mpr rfl))

include A in
theorem graph_mem {f : ℕ → ZFSet.{0}} (h : graph f ∈ M) (n : ℕ) : f n ∈ M :=
  A.second (a := nat n) (A.P.down h ((mem_graph _ n _).mpr rfl))

include A in
theorem neg_mem {c : Code} (h : c.raw ∈ M) : c.neg.raw ∈ M :=
  A.base.pair (A.nat_mem 0) h

include A in
theorem diff_mem {a b : Code} (ha : a.raw ∈ M) (hb : b.raw ∈ M) :
    (a.meet b.neg).raw ∈ M := A.meet_mem ha (A.neg_mem hb)

theorem refine_le (p q : A.P.Conditions) (h : (A.rep p).denote ⊆ (A.rep q).denote) :
    A.P.le p q := (A.order _ _).mpr (by rw [Set.sdiff_eq_empty.mpr h,measure_empty])

theorem upwards (hx : x ∈ R M) {p q : A.P.Conditions} (hp : p ∈ A.G x)
    (h : A.P.le p q) : q ∈ A.G x := by
  by_contra hn
  apply hx _ (A.diff_mem (A.ground p) (A.ground q))
  · rw [Code.denote_meet]
    exact (A.order _ _).mp h
  · rw [Code.denote_meet]
    exact ⟨hp,hn⟩

theorem below (hx : x ∈ R M) {c : Code} (hc : c.raw ∈ M) (h : x ∈ c.denote) :
    ∃ p ∈ A.G x, A.rep p = c := by
  obtain ⟨p,hp⟩ := A.all c hc (fun h0 => hx c hc h0 h)
  exact ⟨p,show x ∈ (A.rep p).denote from hp.symm ▸ h,hp⟩

theorem directed (hx : x ∈ R M) {p q : A.P.Conditions} (hp : p ∈ A.G x)
    (hq : q ∈ A.G x) : ∃ r ∈ A.G x, A.P.le r p ∧ A.P.le r q := by
  obtain ⟨r,hr,e⟩ := A.below hx (A.meet_mem (A.ground p) (A.ground q))
    (by rw [Code.denote_meet]; exact ⟨hp,hq⟩)
  refine ⟨r,hr,A.refine_le _ _ ?_,A.refine_le _ _ ?_⟩
  · rw [e,Code.denote_meet]
    exact Set.inter_subset_left
  · rw [e,Code.denote_meet]
    exact Set.inter_subset_right

theorem dominates {p : A.P.Conditions} {c : Code} (h : c.raw ∈ M)
    (hle : fairHaar ((A.rep p).denote \ c.denote) = 0)
    (hx : x ∈ R M) (hp : p ∈ A.G x) : x ∈ c.denote := by
  by_contra hn
  exact hx _ (A.diff_mem (A.ground p) h) (by rw [Code.denote_meet]; exact hle)
    (by rw [Code.denote_meet]; exact ⟨hp,hn⟩)

/-- Boolean join of each row of an arbitrary ground relation. The sequence
of joins is coded in the same ground. -/
theorem row_joins {D : ZFSet.{0}} (hD : D ∈ M) :
    ∃ c : ℕ → Code, graph (fun n => (c n).raw) ∈ M ∧
      ∀ n, (∀ p : A.P.Conditions, pair (nat n) p.val ∈ D →
        fairHaar ((A.rep p).denote \ (c n).denote) = 0) ∧
      ∀ x, x ∈ R M → (x ∈ (c n).denote ↔ ∃ p ∈ A.G x, pair (nat n) p.val ∈ D) := by
  obtain ⟨s,hs,choose⟩ := A.choose hD
  let c (n : ℕ) := Code.join (s n)
  have hc : graph (fun n => (c n).raw) ∈ M := A.tag_mem hs
  refine ⟨c,hc,fun n => ?_⟩
  have hu : (c n).raw ∈ M := A.graph_mem hc n
  have cover (p : A.P.Conditions) (h : pair (nat n) p.val ∈ D) :
      fairHaar ((A.rep p).denote \ (c n).denote) = 0 := by
    by_contra hpos
    obtain ⟨q,he⟩ := A.all _ (A.diff_mem (A.ground p) hu)
      (by rw [Code.denote_meet]; exact hpos)
    have hsub : (A.rep q).denote = (A.rep p).denote \ (c n).denote := by
      rw [he,Code.denote_meet]
      rfl
    obtain ⟨k,hk⟩ := Dyadic.exists_majority (A.rep q).measurable (A.pos q)
    have witness : eligible A.P A.rep D n k p :=
      ⟨h,q,A.refine_le _ _ (by rw [hsub]; exact Set.sdiff_subset),hk⟩
    obtain ⟨t,⟨_,r,hrt,hr⟩,ht⟩ := (choose n k).resolve_right
      (fun hh => hh.1 ⟨p,witness⟩)
    apply Dyadic.intersect (A.rep r).measurable hk hr
    refine measure_mono_null ?_ ((A.order _ _).mp hrt)
    rintro y ⟨hy,hyr⟩
    rw [hsub] at hy
    exact ⟨hyr,fun hyt => hy.2 (Set.mem_iUnion.mpr ⟨k,ht.symm ▸ hyt⟩)⟩
  refine ⟨cover,fun z hz => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp h
    rcases choose n k with ⟨p,hp,he⟩ | ⟨_,he⟩
    · rw [he] at hk
      exact ⟨p,hk,hp.1⟩
    · rw [he,Code.denote_empty] at hk
      exact hk.elim
  · rintro ⟨p,hp,h⟩
    exact A.dominates hu (cover p h) hz hp

theorem meets (hx : x ∈ R M) {D : ZFSet.{0}} (hD : D ∈ M)
    (dense : ∀ p : A.P.Conditions, ∃ q, A.P.le q p ∧ q.val ∈ D) :
    ∃ p ∈ A.G x, p.val ∈ D := by
  obtain ⟨c,hc,hrows⟩ := A.row_joins (A.base.prod (A.base.singleton (A.nat_mem 0)) hD)
  obtain ⟨_,h⟩ := hrows 0
  suffices hx' : x ∈ (c 0).denote by
    obtain ⟨p,hp,hp'⟩ := (h x hx).mp hx'
    exact ⟨p,hp,(pair_mem_prod.mp hp').2⟩
  by_contra hn
  obtain ⟨p,_,he⟩ := A.below hx (A.neg_mem (show (c 0).raw ∈ M from A.graph_mem hc 0)) hn
  obtain ⟨q,hqp,hq⟩ := dense p
  obtain ⟨z,hz,hzR⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (A.pos q)
    (ae_restrict_of_ae (R_ae M A.count))
  have hz' : z ∈ (A.rep p).denote := A.upwards hzR (p := q) hz hqp
  rw [he] at hz'
  exact hz' ((h z hzR).mpr ⟨q,hz,pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,hq⟩⟩)

theorem generic (hx : x ∈ R M) : Generic A.P (A.G x) := by
  refine ⟨?_,fun _ _ => A.directed hx,fun _ _ => A.upwards hx,fun h _ => A.meets hx h⟩
  have hb : (Code.bit 0).raw ∈ M := A.nat_mem 0
  have he : Code.empty.raw ∈ M := A.diff_mem hb hb
  obtain ⟨p,hp,_⟩ := A.below hx (A.neg_mem he) (by simp [Code.denote,Code.denote_empty])
  exact ⟨p,hp⟩

theorem ground_subset (hx : x ∈ R M) : M ⊆ A.ext x := by
  intro a ha
  exact ZFSet.mem_range.mpr ⟨⟨⟨_,A.check_mem ha⟩,check_hn _ a⟩,val_check _ (A.generic hx) a⟩

end RandomModel
end IU1082
