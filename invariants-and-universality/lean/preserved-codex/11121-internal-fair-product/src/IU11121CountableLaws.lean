import IU11121DisjointParts
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}
variable {D E F K M L : N V} {l h o z : V.obj}

open IU11121.Forcing (Intersection intersection cap_event)
variable (P : Data V j x b c f g)

theorem Prefixes.union_back (h : Prefixes V b p q) (mp : V.Map p V.omega b)
    (un : UnionSeq V.toSets q a) : UnionSeq V.toSets p a := by
  intro z
  rw [un]
  constructor
  · rintro ⟨i,hi,m⟩
    obtain ⟨n,hn,r⟩ := ((joined_iff (V := V) mp hi).mp (h.read mp i hi) z).mp m
    exact ⟨n,V.omega_ord.1 _ hi _ hn,r⟩
  · rintro ⟨i,hi,m⟩
    exact ⟨_,V.laws.infinity.1.2 _ hi,(h.2.2 _ hi _).mpr (.inr m)⟩

include P

theorem Data.compare_totals (mp : V.Map p V.omega b) (mq : V.Map q V.omega b)
    (ps : Totals V g p s) (qt : Totals V g q t)
    (sub : ∀ n, V.mem n V.omega → V.sub (V.app p n) (V.app q n)) :
    ∀ n, V.mem n V.omega → V.sub (V.app s n) (V.app t n) := by
  obtain ⟨_,ms⟩ := ps.1
  obtain ⟨_,mt⟩ := qt.1
  have ind := V.induct (push s (V.env t)) (fun z =>
    ∀ a d, V.atPair (z 1) (z 0) a → V.atPair (z 2) (z 0) d → V.sub a d) (by sets16410)
  have inv : ∀ n, V.mem n V.omega → ∀ a d, V.atPair s n a → V.atPair t n d → V.sub a d := by
    apply ind
    · intro a d sa td
      change V.atPair s V.empty a at sa
      change V.atPair t V.empty d at td
      rw [← map_at ms sa,← map_at mt td,ps.2.1,qt.2.1]
      exact fun _ h => h
    intro n hn ih a d sa td
    change V.atPair s (V.succ n) a at sa
    change V.atPair t (V.succ n) d at td
    have sn := V.laws.infinity.1.2 _ hn
    have h := ps.2.2 n hn
    have k := qt.2.2 n hn
    rw [← map_at ms sa,← map_at mt td]
    exact add_mono h.1 (P.cut (mp.2 _ hn).1) (ps.2.2 _ sn).1
      k.1 (P.cut (mq.2 _ hn).1) (qt.2.2 _ sn).1 h.2 k.2
      (ih _ _ (ms.2 _ hn).2 (mt.2 _ hn).2) (P.mono (mp.2 _ hn).1 (mq.2 _ hn).1 (sub n hn))
  exact fun n hn => inv _ hn _ _ (ms.2 _ hn).2 (mt.2 _ hn).2

/-- All finite sums are actual ground cuts, including those at nonstandard
indices. The infinite bound is expressed pointwise, so divergence needs
no additional real object. -/
theorem Data.countable_subadditive (mp : V.Map p V.omega b) (un : UnionSeq V.toSets p a)
    (tot : Totals V g p s) (z : V.obj) :
    V.mem z (V.app g a) → ∃ n, V.mem n V.omega ∧ V.mem z (V.app s n) := by
  obtain ⟨q,qs⟩ := P.prefixes mp
  obtain ⟨r,mr,apart,rs,df⟩ := P.differences mp qs
  obtain ⟨v,vt,eq⟩ := P.prefix_charges mr rs apart
  have le := P.compare_totals mr mp vt tot (fun _ hn t ht => ((df _ hn t).mp ht).1)
  intro h
  obtain ⟨n,hn,w⟩ := (P.continuous qs.1 qs.increasing (qs.union mp un) z).mp h
  exact ⟨n,hn,le n hn z (by rwa [eq _ hn])⟩

theorem Data.countable_additive (mp : V.Map p V.omega b) (un : UnionSeq V.toSets p a)
    (tot : Totals V g p s) (apart : Apart V p) (z : V.obj) :
    V.mem z (V.app g a) ↔ ∃ n, V.mem n V.omega ∧ V.mem z (V.app s n) := by
  obtain ⟨q,qs⟩ := P.prefixes mp
  obtain ⟨v,vt,eq⟩ := P.prefix_charges mp qs apart
  have le := P.compare_totals mp mp tot vt (fun _ _ _ h => h)
  refine ⟨P.countable_subadditive mp un tot z,?_⟩
  rintro ⟨n,hn,w⟩
  have h := le n hn z w
  rw [eq _ hn] at h
  exact (P.continuous qs.1 qs.increasing (qs.union mp un) z).mpr ⟨n,hn,h⟩

theorem Data.series (mp : V.Map p V.omega b) (un : UnionSeq V.toSets p a) :
    ∃ s, Totals V g p s ∧
      (∀ t, (∀ n, V.mem n V.omega → V.sub (V.app s n) t) → V.sub (V.app g a) t) ∧
      (Apart V p → ∀ z, V.mem z (V.app g a) ↔ ∃ n, V.mem n V.omega ∧ V.mem z (V.app s n)) := by
  obtain ⟨s,tot⟩ := P.totals mp
  refine ⟨s,tot,?_,P.countable_additive mp un tot⟩
  intro t bound z hz
  obtain ⟨n,hn,w⟩ := P.countable_subadditive mp un tot z hz
  exact bound _ hn z w

theorem Data.disjoint_readout (mp : V.Map p V.omega b) (un : UnionSeq V.toSets p a) :
    ∃ q r s, Prefixes V b p q ∧ V.Map r V.omega b ∧ Apart V r ∧
      (∀ n, V.mem n V.omega → Diff V.toSets (V.app p n) (V.app q n) (V.app r n)) ∧
      UnionSeq V.toSets r a ∧ Totals V g r s ∧
      (∀ n, V.mem n V.omega → V.app s n = V.app g (V.app q n)) ∧
      ∀ z, V.mem z (V.app g a) ↔ ∃ n, V.mem n V.omega ∧ V.mem z (V.app s n) := by
  obtain ⟨q,qs⟩ := P.prefixes mp
  obtain ⟨r,mr,apart,rs,df⟩ := P.differences mp qs
  obtain ⟨s,tot,eq⟩ := P.prefix_charges mr rs apart
  have ur := rs.union_back mr (qs.union mp un)
  exact ⟨q,r,s,qs,mr,apart,df,ur,tot,eq,P.countable_additive mr ur tot apart⟩

end
end IU11121.ProductSpace

