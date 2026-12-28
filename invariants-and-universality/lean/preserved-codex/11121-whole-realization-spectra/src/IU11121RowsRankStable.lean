import IU11121RowsRankChain
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


def RankGap (V : ZFCModel.{0}) (g μ f a e u : V.obj) :=
  ∃ n j q t h x y w v, u = V.ordered n j ∧ V.atPair f j q ∧ V.atPair g a t ∧
    V.atPair g e h ∧ V.atPair t n x ∧ V.atPair h n y ∧
    V.atPair μ x w ∧ V.atPair μ y v ∧ ¬ V.mem q w ∧ V.mem q v

theorem gap_read (p : Probability V.toSets S c μ) (tg : Tables V c g K)
    (mf : V.Map f V.omega Q) (ma : V.mem a V.omegaOne) (me : V.mem e V.omegaOne)
    (mn : V.mem n V.omega) (mj : V.mem j V.omega) :
    RankGap V g μ f a e (V.ordered n j) ↔
      ¬ V.mem (V.app f j) (V.app μ (V.app (V.app g a) n)) ∧
        V.mem (V.app f j) (V.app μ (V.app (V.app g e) n)) := by
  obtain ⟨_,mm⟩ := p.2.1
  constructor
  · rintro ⟨_,_,q,t,h,x,y,w,v,eq,r,s,k,l,m,i,o,u,d⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    rw [← map_at tg.1 s] at l
    rw [← map_at tg.1 k] at m
    rw [map_at mf r,map_at (tg.2 _ ma) l,map_at (tg.2 _ me) m,map_at mm i,map_at mm o]
    exact ⟨u,d⟩
  rintro ⟨u,d⟩
  exact ⟨_,_,_,_,_,_,_,_,_,rfl,(mf.2 _ mj).2,(tg.1.2 _ ma).2,(tg.1.2 _ me).2,
    ((tg.2 _ ma).2 _ mn).2,((tg.2 _ me).2 _ mn).2,(mm.2 _ ((tg.2 _ ma).2 _ mn).1).2,
      (mm.2 _ ((tg.2 _ me).2 _ mn).1).2,u,d⟩

theorem rank_growth (p : Probability V.toSets S c μ) (chain : RankChain V c F z g K)
    (mb : V.mem b V.omegaOne) (ab : V.mem a b) (mn : V.mem n V.omega) :
    V.sub (V.app μ (V.app (V.app g (V.succ a)) n)) (V.app μ (V.app (V.app g b) n)) := by
  have sa := next_countable ((one_ord V).1 _ mb _ ab)
  apply IU11122.measure_mono p ((chain.1.2 _ sa).2 _ mn).1 ((chain.1.2 _ mb).2 _ mn).1
  rcases (one_ord V).2.2 _ _ sa mb with eq|lt|gt
  · rw [eq];exact fun _ h => h
  · exact chain.2.2 _ _ _ mb lt mn
  rcases (V.mem_succ _ _).mp gt with ba|rfl
  · exact (not_self V _ ((one_ord V).2.1 _ mb _ ab _ ba)).elim
  exact (not_self V _ ab).elim

theorem rank_stable (p : Probability V.toSets S c μ) (chain : RankChain V c F z g K) :
    ∃ a, V.mem a V.omegaOne ∧ ∀ n, V.mem n V.omega →
      V.app μ (V.app (V.app g a) n) = V.app μ (V.app (V.app g (V.succ a)) n) := by
  obtain ⟨Q,f,rq,mf,of'⟩ := IU11122.ratio_codes V
  obtain ⟨J,jp⟩ := V.cartesian V.omega V.omega
  obtain ⟨R,hR⟩ := V.relate V.omegaOne J (push g (push μ (V.env f)))
    (fun s => ∃ e, e = V.succ (s 0) ∧ RankGap V (s 2) (s 3) (s 4) (s 0) e (s 1))
    (by
      apply D.some; apply D.both; exact D.succEq V 0 1
      unfold RankGap; int16410)
  by_contra no
  apply smaller V.laws.omegaOne_spec.1 V.laws.omegaOne_spec.2.1
  refine ZFCModel.trans (disjoint_codes hR ?_ ?_) (square (M := V) ⟨V.omega_card,.inl rfl⟩ jp)
  · intro a ma
    have me := next_countable ma
    have ae := (V.mem_succ a a).mpr (.inr rfl)
    by_contra none
    refine no ⟨_,ma,?_⟩
    intro n mn
    have mx := ((chain.1.2 _ ma).2 _ mn).1
    have my := ((chain.1.2 _ me).2 _ mn).1
    apply sub_eq (V := V) (IU11122.measure_mono p mx my (chain.2.2 _ _ _ me ae mn))
    intro q mq
    by_contra miss
    obtain ⟨j,mj,rfl⟩ := of' _ ((rq _).mpr (((p.2.2.1 _ my).2.1 _ mq).1))
    exact none ⟨_,(jp _).mpr ⟨_,_,mn,mj,rfl⟩,_,rfl,
      (gap_read p chain.1 mf ma me mn mj).mpr ⟨miss,mq⟩⟩
  intro a b u ma mb mu h k
  obtain ⟨n,j,mn,mj,rfl⟩ := (jp _).mp mu
  obtain ⟨_,rfl,ha⟩ := h
  obtain ⟨_,rfl,hb⟩ := k
  obtain ⟨na,ya⟩ := (gap_read p chain.1 mf ma (next_countable ma) mn mj).mp ha
  obtain ⟨nb,yb⟩ := (gap_read p chain.1 mf mb (next_countable mb) mn mj).mp hb
  rcases (one_ord V).2.2 _ _ ma mb with eq|l|l
  · exact eq
  · exact (nb (rank_growth p chain mb l mn _ ya)).elim
  exact (na (rank_growth p chain ma l mn _ yb)).elim

end
end IU11121.Spectra.FreshRows
