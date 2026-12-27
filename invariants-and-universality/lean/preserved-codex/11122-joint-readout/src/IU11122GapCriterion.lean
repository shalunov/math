import IU11122Neighborhoods

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

def PositiveCodes (V : ZFCModel.{0}) (Q : V.obj) := ∀ q, V.mem q Q ↔ PosRat V.toSets q

theorem upper_one (V : ZFCModel.{0}) : PosRat V.toSets (V.ordered V.one V.one) :=
  positive (V := V) N.one_pos N.one_pos

theorem lower_tail (hQ : PositiveCodes V Q) (h : Lower V L V.omega Q z q) :
    TailTest V true L V.omega z q := by
  obtain ⟨mq,r,mr,lt,i,mi,hi⟩ := h
  refine ⟨i,mi,fun n mn ni => ?_⟩
  obtain ⟨e,b,v,eq,lk,hh⟩ := hi n mn ni
  have vr : RatLT V.toSets r v := hh
  have pr := (hQ _).mp mr
  exact ⟨_,_,_,eq,lk,rate_trans ((hQ _).mp mq) pr (lt_pos pr vr) lt vr⟩

theorem lower_set (V : ZFCModel.{0}) (L Q z : V.obj) :
    ∃ y, ∀ q, V.mem q y ↔ Lower V L V.omega Q z q := by
  obtain ⟨y,hy⟩ := V.cut Q (push L (push V.omega (push Q (V.env z))))
    (fun s => Lower V (s 1) (s 2) (s 3) (s 4) (s 0)) (dLower V 1 2 3 4 0)
  exact ⟨y,fun q => (hy _).trans (and_iff_right_of_imp fun h => h.1)⟩

theorem pass_limit (lx : Lexicon V J A L) (inp : Inputs V J X) (mz : V.mem z X)
    (hQ : PositiveCodes V Q) (ho : UnitOne V.toSets o) (test : Pass V L V.omega Q o z)
    (hy : ∀ q, V.mem q y ↔ Lower V L V.omega Q z q) :
    Normalized V y ∧ Tends V L z y := by
  obtain ⟨⟨a,_,ha⟩,⟨b,mb,bo,ub⟩,gap⟩ := test
  have pb := (hQ _).mp mb
  have low (q) (m : V.mem q y) := lower_tail hQ ((hy q).mp m)
  have pq (q) (m : V.mem q y) := (hQ _).mp ((hy q).mp m).1
  have small (q) (m : V.mem q y) :=
    tail_separation lx inp mz (pq q m) pb (low q m) ub
  have outside : ¬ V.mem b y := by
    intro h
    have e := small b h
    obtain ⟨i,j,_,hj,rfl⟩ := read_pos pb
    exact (lt_irrefl _) ((frac_lt hj hj).mp e)
  refine ⟨⟨⟨⟨b,pb,outside⟩,?_,?_⟩,nonempty_set (M := V) ((hy _).mpr ha),
    o,ho,?_,fun e => outside (e.symm ▸ bo)⟩,low,?_⟩
  · intro q m
    obtain ⟨_,r,mr,h,t⟩ := (hy q).mp m
    obtain ⟨u,pu,l,k⟩ := rate_between (pq _ m) ((hQ _).mp mr) h
    exact ⟨pq _ m,u,(hy _).mpr ⟨(hQ _).mpr pu,r,mr,k,t⟩,l⟩
  · intro q r p m h
    exact (hy _).mpr ⟨(hQ _).mpr p,r,(hQ _).mpr (pq _ m),h,low r m⟩
  · intro q m
    exact (ho _).mpr ⟨pq _ m,rate_trans (pq _ m) pb (upper_one V) (small q m) ((ho _).mp bo).2⟩
  · rintro r pr ⟨q,p,nq,h⟩
    obtain ⟨u,pu,l,k⟩ := rate_between p pr h
    exact (gap u ((hQ _).mpr pu) r ((hQ _).mpr pr) k).resolve_left
      (fun t => nq ((hy _).mpr ⟨(hQ _).mpr p,u,(hQ _).mpr pu,l,t⟩))

theorem limit_pass (lx : Lexicon V J A L) (inp : Inputs V J X) (mz : V.mem z X)
    (hQ : PositiveCodes V Q) (ho : UnitOne V.toSets o) (cy : Normalized V y)
    (conv : Tends V L z y) :
    Pass V L V.omega Q o z ∧ ∀ q, V.mem q y ↔ Lower V L V.omega Q z q := by
  have iff' (q) : V.mem q y ↔ Lower V L V.omega Q z q := by
    constructor
    · intro m
      obtain ⟨p,r,mr,h⟩ := cy.1.2.1 _ m
      exact ⟨(hQ _).mpr p,r,(hQ _).mpr (normal_mem cy mr).1,h,conv.1 _ mr⟩
    rintro ⟨mq,r,mr,h,t⟩
    by_contra no
    have pr := (hQ _).mp mr
    have e := tail_separation lx inp mz pr pr t (conv.2 r pr ⟨q,(hQ _).mp mq,no,h⟩)
    obtain ⟨i,j,_,hj,rfl⟩ := read_pos pr
    exact (lt_irrefl _) ((frac_lt hj hj).mp e)
  obtain ⟨a,ma⟩ := inhabited_of_ne (V := V) cy.2.1
  obtain ⟨b,⟨pb,lt⟩,nb⟩ := normal_gap cy
  obtain ⟨r,pr,l,k⟩ := rate_between pb (upper_one V) lt
  refine ⟨⟨⟨a,(hQ _).mpr (normal_mem cy ma).1,(iff' _).mp ma⟩,
    ⟨r,(hQ _).mpr pr,(ho _).mpr ⟨pr,k⟩,conv.2 _ pr ⟨b,pb,nb,l⟩⟩,?_⟩,iff'⟩
  intro q mq r mr h
  by_cases m : V.mem q y
  · exact .inl (conv.1 q m)
  exact .inr (conv.2 r ((hQ _).mp mr) ⟨q,(hQ _).mp mq,m,h⟩)

theorem pass_iff (lx : Lexicon V J A L) (inp : Inputs V J X) (mz : V.mem z X)
    (hQ : PositiveCodes V Q) (ho : UnitOne V.toSets o) :
    Pass V L V.omega Q o z ↔ ∃ y, Normalized V y ∧ Tends V L z y := by
  obtain ⟨y,hy⟩ := lower_set V L Q z
  exact ⟨fun h => ⟨y,pass_limit lx inp mz hQ ho h hy⟩,
    fun ⟨_,cy,h⟩ => (limit_pass lx inp mz hQ ho cy h).1⟩

end
end IU11122
