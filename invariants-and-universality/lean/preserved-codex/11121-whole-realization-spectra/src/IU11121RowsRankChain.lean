import IU11121RowsRankTable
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


def RankUnion (V : ZFCModel.{0}) (h a n t : V.obj) :=
  ∀ y, V.mem y t ↔ ∃ e f w, (V.mem e a ∨ e = a) ∧ V.atPair h e f ∧ V.atPair f n w ∧ V.mem y w

theorem table_union (sig : Sigma V.toSets S c) (tab : Tables V c h K)
    (ma : V.mem a V.omegaOne) (mn : V.mem n V.omega) :
    ∃ t, V.mem t c ∧ RankUnion V h a n t := by
  obtain ⟨R,hR⟩ := V.relate (V.succ a) c (push h (V.env n))
    (fun s => ∃ f, V.atPair (s 2) (s 0) f ∧ V.atPair f (s 3) (s 1)) (by sets16410)
  have sub := (one_ord V).1 _ (next_countable ma)
  obtain ⟨g,mg,ev⟩ := select hR (by
    intro e me
    have mw := sub _ me
    exact ⟨_,((tab.2 _ mw).2 _ mn).1,_,(tab.1.2 _ mw).2,((tab.2 _ mw).2 _ mn).2⟩)
  obtain ⟨t,mt,un⟩ := small_cup sig (below_one (next_countable ma)) mg
  refine ⟨_,mt,?_⟩
  intro y
  rw [un]
  constructor
  · rintro ⟨e,me,m⟩
    obtain ⟨f,hf,hg⟩ := ev e me
    exact ⟨_,_,_,(V.mem_succ _ _).mp me,hf,hg,m⟩
  rintro ⟨e,f,w,le,hf,hw,m⟩
  have me := (V.mem_succ _ _).mpr le
  obtain ⟨F,hF,hg⟩ := ev e me
  change V.atPair h e F at hF
  change V.atPair F n (V.app g e) at hg
  rw [← map_at tab.1 hF] at hg
  rw [← map_at tab.1 hf] at hw
  rw [← map_at (tab.2 _ (sub _ me)) hw,map_at (tab.2 _ (sub _ me)) hg] at m
  exact ⟨_,me,m⟩

def RankChain (V : ZFCModel.{0}) (c F z g K : V.obj) :=
  Tables V c g K ∧ (∀ a n, V.mem a V.omegaOne → V.mem n V.omega →
    RankBand V F z n a (V.app (V.app g a) n)) ∧
    ∀ a b n, V.mem b V.omegaOne → V.mem a b → V.mem n V.omega →
      V.sub (V.app (V.app g a) n) (V.app (V.app g b) n)

theorem rank_chain (sig : Sigma V.toSets S c) (codes : OrderCodes V S c z F J) :
    ∃ g K, RankChain V c F z g K := by
  obtain ⟨K,hK⟩ := V.cartesian V.omega c
  obtain ⟨h,tab,ev⟩ := choose_table hK (push F (V.env z))
    (fun s a n t => RankBand V (s 0) (s 1) n a t)
    (by intro idx a n t; unfold RankBand; int16410)
    (fun _ _ ma mn => rank_separators sig codes ma mn)
  change ∀ a n, V.mem a V.omegaOne → V.mem n V.omega → RankBand V F z n a
    (V.app (V.app h a) n) at ev
  obtain ⟨g,tg,read⟩ := choose_table hK (V.env h)
    (fun s a n t => RankUnion V (s 0) a n t)
    (by intro idx a n t;unfold RankUnion;int16410)
    (fun _ _ ma mn => table_union sig tab ma mn)
  change ∀ a n, V.mem a V.omegaOne → V.mem n V.omega → RankUnion V h a n
    (V.app (V.app g a) n) at read
  refine ⟨_,_,tg,?_,?_⟩
  · intro a n ma mn
    apply (rank_band_iff codes mn).mpr
    intro d md
    rw [read a n ma mn]
    constructor
    · rintro ⟨e,f,w,le,hf,hw,hit⟩
      have me := (one_ord V).1 _ (next_countable ma) _ ((V.mem_succ _ _).mpr le)
      rw [← map_at tab.1 hf] at hw
      rw [← map_at (tab.2 _ me) hw] at hit
      have l := ((rank_band_iff codes mn).mp (ev e n me mn) d md).mp hit
      exact le.elim (fun lt => (one_ord V).2.1 _ ma _ lt _ l) fun eq => eq ▸ l
    intro m
    exact ⟨_,_,_,.inr rfl,(tab.1.2 _ ma).2,((tab.2 _ ma).2 _ mn).2,
      ((rank_band_iff codes mn).mp (ev a n ma mn) d md).mpr m⟩
  intro a b n mb ab mn y my
  obtain ⟨e,f,w,le,hf,hw,hit⟩ := (read _ _ ((one_ord V).1 _ mb _ ab) mn y).mp my
  exact (read _ _ mb mn y).mpr ⟨_,_,_,.inl (le.elim (fun m => (one_ord V).2.1 _ mb _ ab _ m)
    fun eq => eq.symm ▸ ab),hf,hw,hit⟩

end
end IU11121.Spectra.FreshRows
