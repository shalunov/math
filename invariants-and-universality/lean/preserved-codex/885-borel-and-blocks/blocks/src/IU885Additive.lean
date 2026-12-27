import IU885Cuts

/-! The donor's strict lower cuts give exactly the finite-additivity
predicate on the receiver's rational pairs, including the zero branches. -/
namespace InvariantsUniversality.Internal884.Q885.Transfer
open ZF InvariantsUniversality.Internal884.Bind IU822Internal.DiagProb IU822Internal.Fair
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {x y z X Y U : M}

theorem split_price (ad : AD M) (hx : borel X) (hy : borel Y)
    (hu : union2 X Y U) (hd : IU845.Disjoint X Y) (t : Price M) :
    below U t ↔ ∃ a b : Price M, (a = 0 ∨ below X a) ∧ (b = 0 ∨ below Y b) ∧ t < a + b := by
  have h := finite_content (zf822 M)
  exact h.split (regular_borel _ (ad822 ad) h hx) (regular_borel _ (ad822 ad) h hy) hu hd t

theorem price_raise (a : Price M) (ha : below X a) : ∃ b : Price M, a < b ∧ below X b := by
  obtain ⟨t,j,k⟩ := below_iff.mp ha
  obtain ⟨u,h,l⟩ := gap_one j
  exact ⟨_,by simpa only [add_zero] using (Q.add_lt_add_iff_left a).mpr h,below_witness l k⟩

theorem split_strict (ad : AD M) (hx : borel X) (hy : borel Y) (hu : union2 X Y U)
    (hd : IU845.Disjoint X Y) {a b : Price M} (ha : below X a) (hb : below Y b) :
    below U (a+b) := by
  obtain ⟨t,l,k⟩ := price_raise _ ha
  exact (split_price ad hx hy hu hd _).mpr
    ⟨t,b,.inr k,.inr hb,(Q.add_lt_add_iff_right _).mpr l⟩

theorem zero_price_sum (ad : AD M) (hx : borel X) (hy : borel Y) (hu : union2 X Y U)
    (hd : IU845.Disjoint X Y) (hU : borel U) (v : coinValue X x)
    (w : coinValue Y y) (t : coinValue U z) (e : IU845.EmptySet x) : y = z := by
  refine sub_antisymm (price_mono hy.1 w t (fun _ h => (hu _).mpr (.inr h))) ?_
  intro p hp
  obtain ⟨r,rfl,k⟩ := price_type hU.1 t hp
  obtain ⟨a,b,m,n,l⟩ := (split_price ad hx hy hu hd r).mp k
  obtain rfl := m.resolve_right (fun h => e _ ((price_read v a).mpr h))
  rw [zero_add] at l
  exact (price_read w r).mpr
    ((n.resolve_left (fun h => (not_lt_of_ge r.nonneg) (h ▸ l))).down l.le)

theorem zero_lower (v : coinValue X x) (hx : borel X) (e : ¬ IU845.EmptySet x) :
    below X (0 : Price M) := by
  by_contra h
  apply e
  intro p a
  obtain ⟨t,_,l⟩ := price_type hx.1 v a
  exact h (l.down t.nonneg)

theorem cut_additive (ad : AD M) (hx : borel X) (hy : borel Y) (hu : union2 X Y U)
    (hd : IU845.Disjoint X Y) (hU : borel U) (v : coinValue X x)
    (w : coinValue Y y) (t : coinValue U z) : IU845.CutSum ωₘ x y z := by
  by_cases ex : IU845.EmptySet x
  · exact .inl ⟨ex,zero_price_sum ad hx hy hu hd hU v w t ex⟩
  by_cases ey : IU845.EmptySet y
  · exact .inr (.inl ⟨ey,zero_price_sum ad hy hx (fun r => (hu r).trans or_comm)
      (fun r k h => hd r h k) hU w v t ey⟩)
  have sx := price_mono hx.1 v t (fun _ h => (hu _).mpr (.inl h))
  have sy := price_mono hy.1 w t (fun _ h => (hu _).mpr (.inr h))
  refine .inr (.inr ⟨ex,ey,fun h => ex fun i k => h i (sx _ k),sx,sy,?_,?_⟩)
  · intro p q hp hq a b e
    obtain ⟨r,rfl,hr⟩ := price_type hx.1 v hp
    obtain ⟨s,rfl,hs⟩ := price_type hy.1 w hq
    obtain ⟨rfl,rfl⟩ := sum_unique e (sum_pair r s)
    apply (lt_one (r+s)).mp
    exact Q.not_le.mp fun le => (split_strict ad hx hy hu hd hr hs).not_cover
      ((cover_one _ hU.1).increase le)
  intro p
  constructor
  · intro a
    obtain ⟨r,rfl,hr⟩ := price_type hU.1 t a
    obtain ⟨b,c,m,n,l⟩ := (split_price ad hx hy hu hd r).mp hr
    have j : below X b := m.elim (fun e => e.symm ▸ zero_lower v hx ex) id
    have k : below Y c := n.elim (fun e => e.symm ▸ zero_lower w hy ey) id
    exact ⟨typed_cut (t.unit (zf822 M) hU.1) a,_,_,_,_,(price_read v b).mpr j,(price_read w c).mpr k,
      sum_pair b c,(below_price r (b+c)).mpr l⟩
  · rintro ⟨m,q,r,a,b,hq,hr,e,l⟩
    obtain ⟨s,rfl,_⟩ := frac822 m
    obtain ⟨j,rfl,hj⟩ := price_type hx.1 v hq
    obtain ⟨k,rfl,hk⟩ := price_type hy.1 w hr
    obtain ⟨rfl,rfl⟩ := sum_unique e (sum_pair j k)
    exact (price_read t s).mpr ((split_strict ad hx hy hu hd hj hk).down
      ((below_price s (j+k)).mp l).le)
end InvariantsUniversality.Internal884.Q885.Transfer
