import IU11122OpenPadding

set_option maxHeartbeats 12000000
set_option maxRecDepth 4200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j x b μ d S c F ν e t y u v w z p q r s l i n : V.obj}
variable {A B C U K L R H Q E G T X : V.obj}

/-- The rounded lower set of cover prices is a proper cut, even when empty. -/
theorem open_price_cut (P : BinaryPushforward V j x b μ d S c F ν)
    (book : OpenBook V S c K H) (seg : UnitSegment V S U) (sub : V.sub A U)
    (cost : OpenPrice V K H c ν A t) : Cut V.toSets t := by
  have bound := open_price_bound P book seg sub cost
  have one := P.product.2.2.2.1.2.2.2.2.1
  refine ⟨⟨frac 1 1,positive N.one_pos N.one_pos,?_⟩,?_,?_⟩
  · intro m
    have lt : RatLT V.toSets (frac 1 1) (frac 1 1) := ((one _).mp (bound _ m)).2
    exact lt_irrefl _ ((frac_lt N.one_pos N.one_pos).mp lt)
  · intro q m
    obtain ⟨pq,r,pr,qr,all⟩ := (cost q).mp m
    obtain ⟨w,pw,qw,wr⟩ := rate_between pq pr qr
    exact ⟨pq,w,(cost w).mpr ⟨pw,r,pr,wr,all⟩,qw⟩
  intro q r pq mr lt
  obtain ⟨pr,w,pw,rw,all⟩ := (cost r).mp mr
  exact (cost q).mpr ⟨pq,w,pw,rate_trans pq pr pw lt rw,all⟩

/-- A single ground graph on the entire internal power set of U. -/
theorem open_price_map (P : BinaryPushforward V j x b μ d S c F ν)
    (book : OpenBook V S c K H) (seg : UnitSegment V S U)
    (cuts : ∀ t, V.mem t T ↔ Cut V.toSets t) :
    ∃ G, V.Map G (V.power U) T ∧
      ∀ A, V.sub A U → OpenPrice V K H c ν A (V.app G A) := by
  obtain ⟨R,hR⟩ := V.relate (V.power U) T (push K (push H (push c (V.env ν))))
    (fun z => RawOpenPrice V (z 2) (z 3) (z 4) (z 5) (z 0) (z 1))
    (dRawOpenPrice V 5 6 7 8 0 1)
  obtain ⟨G,m,rule⟩ := select hR (by
    intro A ma
    have sub := (V.laws.power_spec _ _).mp ma
    obtain ⟨t,cost,_⟩ := open_price_set P.prob book A
    exact ⟨t,(cuts _).mpr (open_price_cut P book seg sub cost),
      (rawOpenPrice_iff P.prob book).mpr cost⟩)
  exact ⟨G,m,fun A sub => (rawOpenPrice_iff P.prob book).mp
    (rule A ((V.laws.power_spec _ _).mpr sub))⟩

/-- One catalog and decoder, finite charges on all lists, and a bounded
positive-rational price cut for each internal subset of the unit segment. -/
structure RationalOpenPrices (V : ZFCModel.{0}) (x b μ S c F ν U K H T G : V.obj) : Prop where
  segment : UnitSegment V S U
  full : Pre V.toSets x F U x
  book : OpenBook V S c K H
  cuts : ∀ t, V.mem t T ↔ Cut V.toSets t
  graph : V.Map G (V.power U) T
  wide : V.mem (V.app H (wideCode V)) c ∧ V.sub U (V.app H (wideCode V)) ∧
    Pre V.toSets x F (V.app H (wideCode V)) x ∧
    V.app ν (V.app H (wideCode V)) = V.app μ x ∧ UnitOne V.toSets (V.app μ x)
  pull : ∀ i, V.mem i K → ∃ t, V.mem t b ∧ Pre V.toSets x F (V.app H i) t ∧
    V.app ν (V.app H i) = V.app μ t
  charges : ∀ p, V.Map p V.omega K → ∃ E s, EventList V K H c p E ∧ V.Map s V.omega T ∧
    Totals V ν E s ∧ (∀ n, V.mem n V.omega → OpenDecode V S (V.app p n) (V.app E n)) ∧
    ∀ L v, EventList V K H c p L → Totals V ν L v → L = E ∧ v = s
  padding : ∀ A, V.sub A U → ∃ p E s, OneInterval V K H c ν A (V.app μ x) p E s
  price : ∀ A, V.sub A U → Cut V.toSets (V.app G A) ∧ V.sub (V.app G A) (V.app μ x) ∧
    RawOpenPrice V K H c ν A (V.app G A) ∧ OpenPrice V K H c ν A (V.app G A)

theorem rational_open_cover_cost (P : BinaryPushforward V j x b μ d S c F ν) :
    ∃ U K H T G, RationalOpenPrices V x b μ S c F ν U K H T G := by
  obtain ⟨U,seg,full⟩ := make_unit_segment P
  obtain ⟨K,H,book⟩ := open_book P.rays
  obtain ⟨T,cuts⟩ := all_cuts V
  obtain ⟨G,mg,rule⟩ := open_price_map P book seg cuts
  refine ⟨U,K,H,T,G,seg,full,book,cuts,mg,wide_price P book seg,?_,?_,?_,?_⟩
  · intro i mi
    have me := (book.2.1.2 i mi).1
    obtain ⟨t,mt,pre⟩ := P.measurable.2 _ me
    exact ⟨t,mt,pre,P.push _ _ me mt pre⟩
  · intro p mp
    obtain ⟨E,s,ls,tot,dec,uniq⟩ := list_charges P.prob book mp
    obtain ⟨_,ms⟩ := tot.1
    exact ⟨E,s,ls,⟨ms.1,fun n mn => ⟨(cuts _).mpr (tot.2.2 n mn).1,(ms.2 _ mn).2⟩⟩,
      tot,dec,uniq⟩
  · intro A sub
    obtain ⟨p,E,s,one,_⟩ := padded_unit_cover P book seg sub
    exact ⟨p,E,s,one⟩
  intro A sub
  have cost := rule A sub
  exact ⟨open_price_cut P book seg sub cost,open_price_bound P book seg sub cost,
    (rawOpenPrice_iff P.prob book).mpr cost,cost⟩

theorem binary_open_prices (V : ZFCModel.{0}) :
    ∃ j x b μ d S c F ν U K H T G, BinaryPushforward V j x b μ d S c F ν ∧
      RationalOpenPrices V x b μ S c F ν U K H T G := by
  obtain ⟨j,x,b,μ,d,S,c,F,ν,P⟩ := binary_dyadic_pushforward V
  obtain ⟨U,K,H,T,G,cost⟩ := rational_open_cover_cost P
  exact ⟨j,x,b,μ,d,S,c,F,ν,U,K,H,T,G,P,cost⟩

end
end IU11122
