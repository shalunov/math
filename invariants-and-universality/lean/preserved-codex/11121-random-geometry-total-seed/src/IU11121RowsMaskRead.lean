import IU11121RowsRankQuery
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


theorem read_whole (R : RandomOver V W k) {c₀ f₀ : V.obj}
    (G : Data V R.bits R.space R.events c₀ f₀ R.ν) (P : Data V j x b c f g)
    (ls : Lens V R.bits R.space j x h p) :
    ReadsEvent R j h x := by
  have diff : Diff V.toSets x V.empty x := fun z => (and_iff_left (V.laws.empty_spec z)).symm
  exact (read_negative P R G ls (event_empty P.alg) diff).mpr
    (avoids_null P R G (event_empty P.alg) P.empty ls.mh ls.ih)

theorem read_full (R : RandomOver V W k) {c₀ f₀ : V.obj}
    (G : Data V R.bits R.space R.events c₀ f₀ R.ν) (P : Data V j x b c f g)
    (ls : Lens V R.bits R.space j x h p)
    (ma : V.mem a b) (eq : V.app g a = V.app g x) :
    ReadsEvent R j h a := (read_equimass R G P ls ma P.alg.2.1.2.1 (P.sub ma) eq).mpr
      (read_whole R G P ls)

theorem read_diff (R : RandomOver V W k) {c₀ f₀ : V.obj}
    (G : Data V R.bits R.space R.events c₀ f₀ R.ν) (P : Data V j x b c f g)
    (ls : Lens V R.bits R.space j x h p) (ma : V.mem a b) (md : V.mem d b)
    (hit : ReadsEvent R j h a) (dif : Diff V.toSets a d e) :
    ReadsEvent R j h e ↔ ¬ ReadsEvent R j h d := by
  obtain ⟨t,dt⟩ := difference V.laws x d
  have cap : Intersection V.toSets a t e := by
    intro z
    rw [dif,dt]
    exact and_congr_right (fun m => (and_iff_right (P.sub ma _ m)).symm)
  rw [read_meet R G P ls ma (P.diff P.alg.2.1.2.1 md dt) cap,and_iff_right hit,
    read_negative P R G ls md dt]

variable {x' b' c' f' g' l' T' U' : W.obj} {c₀ f₀ : V.obj}
variable (R : RandomOver V W k) (G : Data V R.bits R.space R.events c₀ f₀ R.ν)
  (P : Data V V.omega x b c f g) (ls : Lens V R.bits R.space V.omega x h p)
  (arr : ArrayBit R U') (bl : BlockRead R U' h T') (recT : Recurrent W T')
  (rank : Ranks V x b g l)
  (P' : Data W W.omega x' b' c' f' g') (rank' : Ranks W x' b' g' l')
include G P ls arr bl recT rank P' rank'

theorem read_question {i' : W.obj} (unit : OpenUnit V (V.app g x) i)
    (int' : Interval W.toSets i') (mt : W.mem (W.app l' T') i')
    (sq : ProdSet V.toSets V.omega V.omega Q)
    (mf : V.Map F V.omega Q) (of' : V.Onto F V.omega Q)
    (mu : V.mem u b) (pre : Pre V.toSets x l i u) (hit : ReadsEvent R V.omega h u)
    (d s : V.obj) (j : V.obj) :
    ∃ a, V.mem a b ∧
      (∀ z, V.mem z a ↔ V.mem z u ∧ V.mem j d ∧ ¬ (V.mem j s ↔ V.mem (V.app F j) (V.app l z))) ∧
      (ReadsEvent R V.omega h a ↔ V.mem j d ∧ ¬ (V.mem j s ↔ W.mem (R.old (V.app F j)) (W.app l' T'))) := by
  by_cases m : V.mem j d
  · obtain ⟨a,ma,da,ra⟩ := rank_query R G P ls arr bl recT rank P' rank' unit int' mt sq mf of' (V.app F j)
    have read (z) (mz : V.mem z u) := da z ((pre _).mp mz).1 ((pre _).mp mz).2
    by_cases sj : V.mem j s
    · obtain ⟨e,dif⟩ := difference V.laws u a
      refine ⟨e,P.diff mu ma dif,?_,?_⟩
      · intro z
        rw [dif,and_iff_right m,iff_true_intro sj,true_iff]
        exact and_congr_right fun mz => not_congr (read _ mz)
      rw [read_diff R G P ls mu ma hit dif,ra,and_iff_right m,iff_true_intro sj,true_iff]
    obtain ⟨e,cap⟩ := intersection V.laws u a
    refine ⟨e,P.cap mu ma cap,?_,?_⟩
    · intro z
      rw [cap,and_iff_right m,iff_false_intro sj,false_iff,not_not]
      exact and_congr_right fun mz => read _ mz
    rw [read_meet R G P ls mu ma cap,and_iff_right hit,ra,and_iff_right m,iff_false_intro sj,false_iff,not_not]
  exact ⟨V.empty,event_empty P.alg,fun z => iff_of_false (V.laws.empty_spec _) (fun h => m h.2.1),
    iff_of_false (avoids_null P R G (event_empty P.alg) P.empty ls.mh ls.ih) (fun h => m h.1)⟩

end
end IU11121.Spectra.FreshRows
