import IU11121RowsMaskRead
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


def Mistake (V : ZFCModel.{0}) (u d s l F j a : V.obj) :=
  ∀ z, V.mem z a ↔ V.mem z u ∧ V.mem j d ∧
    ∃ q r, V.atPair F j q ∧ V.atPair l z r ∧ ¬ (V.mem j s ↔ V.mem q r)

theorem mistake_iff (mf : V.Map F V.omega Q) (ml : V.Map l x y) (pre : Pre V.toSets x l i u)
    (mj : V.mem j V.omega) :
    Mistake V u d s l F j a ↔ ∀ z, V.mem z a ↔ V.mem z u ∧ V.mem j d ∧
      ¬ (V.mem j s ↔ V.mem (V.app F j) (V.app l z)) := by
  unfold Mistake
  exact forall_congr' fun z => iff_congr Iff.rfl (and_congr_right fun mz => and_congr_right fun _ =>
    ⟨fun ⟨_,_,f',l',h⟩ => by rw [map_at mf f',map_at ml l'];exact h,fun h =>
      ⟨_,_,(mf.2 _ mj).2,(ml.2 _ ((pre _).mp mz).1).2,h⟩⟩)

variable {x' b' c' f' g' l' T' U' : W.obj} {c₀ f₀ : V.obj}
variable (R : RandomOver V W k) (G : Data V R.bits R.space R.events c₀ f₀ R.ν)
  (P : Data V V.omega x b c f g) (ls : Lens V R.bits R.space V.omega x h p)
  (arr : ArrayBit R U') (bl : BlockRead R U' h T') (recT : Recurrent W T')
  (rank : Ranks V x b g l)
  (P' : Data W W.omega x' b' c' f' g') (rank' : Ranks W x' b' g' l')
include G P ls arr bl recT rank P' rank'

theorem rank_probe {i' : W.obj} (unit : OpenUnit V (V.app g x) i)
    (int' : Interval W.toSets i') (mt : W.mem (W.app l' T') i')
    (sq : ProdSet V.toSets V.omega V.omega Q)
    (mf : V.Map F V.omega Q) (of' : V.Onto F V.omega Q)
    (md : V.mem d V.omega) (s : V.obj) :
    ∃ a, V.mem a b ∧ (∀ z, V.mem z a ↔ V.mem z x ∧ V.mem (V.app l z) i ∧ Probe V F d s (V.app l z)) ∧
      (ReadsEvent R V.omega h a ↔ Probe W (R.old F) (R.old d) (R.old s) (W.app l' T')) := by
  obtain ⟨u,mu,eq,pre⟩ := rank_pull_full P rank unit
  obtain ⟨_,ml⟩ := rank.1
  have hit := read_full R G P ls mu eq
  have ex := read_question R G P ls arr bl recT rank P' rank' unit int' mt sq mf of' mu pre hit d s
  obtain ⟨U,hU⟩ := V.relate V.omega b (push u (push d (push s (push l (V.env F)))))
    (fun z => Mistake V (z 2) (z 3) (z 4) (z 5) (z 6) (z 0) (z 1))
    (by unfold Mistake;sets16410)
  obtain ⟨v,mv,ev⟩ := select hU (fun j mj => by
    obtain ⟨a,ma,da,_⟩ := ex j
    exact ⟨a,ma,(mistake_iff mf ml pre mj).mpr da⟩)
  have val (j) (mj : V.mem j V.omega) := (mistake_iff (d := d) (s := s) (a := V.app v j)
    mf ml pre mj).mp (ev j mj)
  obtain ⟨e,me,un⟩ := union_event P.alg.2.1 mv
  obtain ⟨a,da⟩ := difference V.laws u e
  refine ⟨a,P.diff mu me da,?_,?_⟩
  · intro z
    rw [da,un,← and_assoc,← pre]
    refine and_congr_right fun mz => ⟨?_,?_⟩
    · intro no j q mj edge
      have mj' := V.omega_ord.1 _ md _ mj
      rw [← map_at mf edge]
      exact Classical.byContradiction fun bad => no ⟨j,mj',(val j mj' z).mpr ⟨mz,mj,bad⟩⟩
    rintro probe ⟨j,mj,m⟩
    obtain ⟨_,jd,no⟩ := (val j mj z).mp m
    exact no (probe _ _ jd (mf.2 _ mj).2)
  have read (j) (mj : V.mem j V.omega) :
      ReadsEvent R V.omega h (V.app v j) ↔ V.mem j d ∧
        ¬ (V.mem j s ↔ W.mem (R.old (V.app F j)) (W.app l' T')) := by
    obtain ⟨a,_,spec,rd⟩ := ex j
    rw [V.laws.ext (V.app v j) a (fun z => (val j mj z).trans (spec z).symm),rd]
  rw [read_diff R G P ls mu me hit da,read_union P R G ls mv un,probe_lift R mf md]
  constructor
  · intro no j mj
    have mj' := V.omega_ord.1 _ md _ mj
    exact Classical.byContradiction fun bad => no ⟨j,mj',(read j mj').mpr ⟨mj,bad⟩⟩
  rintro ok ⟨j,mj,m⟩
  obtain ⟨h,no⟩ := (read j mj).mp m
  exact no (ok j h)

end
end IU11121.Spectra.FreshRows
