import IU11121RowsLargest
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem closed_from_inc (sig : Sigma V.toSets p e) (de : V.sub D e) (emp : V.mem V.empty D)
    (cup : ∀ a b, V.mem a D → V.mem b D → V.mem (joinE V a b) D)
    (lim : ∀ g a, V.Map g V.omega D → Inc V.toSets g → UnionSeq V.toSets g a → V.mem a D) :
    UnionClosed V e D := by
  refine ⟨de,emp,?_⟩
  intro f a mf un
  have me := codomain mf de
  obtain ⟨g,pref,_⟩ := IU11122.measurable_prefixes sig me
  have ind := V.induct (push g (V.env D))
    (fun s => ∃ a, V.atPair (s 1) (s 0) a ∧ V.mem a (s 2)) (by int16410)
  have all : ∀ n, V.mem n V.omega → ∃ a, V.atPair g n a ∧ V.mem a D := by
    apply ind
    · exact ⟨_,(pref.1.2 _ V.laws.infinity.1.1).2,by rw [pref.2.1];exact emp⟩
    rintro n mn ⟨u,nu,m⟩
    change V.atPair g n u at nu
    have eq : V.app g (V.succ n) = joinE V (V.app g n) (V.app f n) :=
      V.laws.ext _ _ fun z => (pref.2.2 n mn z).trans (onJ _ _ _ _).symm
    refine ⟨_,(pref.1.2 _ (V.laws.infinity.1.2 _ mn)).2,?_⟩
    rw [eq,map_at pref.1 nu]
    exact cup _ _ m (mf.2 _ mn).1
  have mg : V.Map g V.omega D := by
    refine ⟨pref.1.1,fun n mn => ⟨?_,(pref.1.2 _ mn).2⟩⟩
    obtain ⟨t,nt,mt⟩ := all n mn
    rw [map_at pref.1 nt]
    exact mt
  exact lim _ _ mg pref.increasing (pref.union me un)

theorem charge_max_null (pr : Probability V.toSets p e μ) (cf : ChargeE V e f)
    (df : TwiceBound V e f μ) :
    ∃ u, V.mem u e ∧ qty V f u = 0 ∧
      ∀ v, V.mem v e → qty V f v = 0 → Disjoint V.toSets v u → qty V μ v = 0 := by
  have al := sigma_field pr.1
  obtain ⟨D,cs⟩ := V.cut e (push f (V.env V.empty))
    (fun s => V.atPair (s 1) (s 0) (s 2)) (by int16410)
  have read (a) : V.mem a D ↔ V.mem a e ∧ qty V f a = 0 := by
    refine (cs a).trans (and_congr_right fun ma => ?_)
    change V.atPair f a V.empty ↔ _
    rw [qty_zero cf.1 ma]
    exact ⟨map_at cf.1,fun h => h ▸ (cf.1.2 _ ma).2⟩
  have de : V.sub D e := fun _ m => ((read _).mp m).1
  have cl : UnionClosed V e D := by
    apply closed_from_inc pr.1 de ((read _).mpr ⟨inE al,charge_zero al cf⟩)
    · intro a b ma mb
      obtain ⟨m,z⟩ := (read _).mp ma
      obtain ⟨n,w⟩ := (read _).mp mb
      have l := charge_join_le al cf m n
      rw [z,w,add_zero] at l
      exact (read _).mpr ⟨inJ al m n,le_antisymm l (amount_nonneg _)⟩
    intro g a mg inc un
    have m := codomain mg de
    exact (read _).mpr ⟨pr.1.2.2.2 _ _ m un,le_antisymm (bounded_limit pr cf df m inc un
      (fun _ n => ((read _).mp (mg.2 _ n).1).2.le)) (amount_nonneg _)⟩
  obtain ⟨u,mu,top⟩ := maximal_event pr cl
  exact ⟨_,de _ mu,((read _).mp mu).2,fun _ m z dis => (qty_zero (probability_charge pr).1 m).mpr
    (maximal_off pr cl mu top ((read _).mpr ⟨m,z⟩) dis)⟩

end
end IU11121.Spectra.FreshRows
