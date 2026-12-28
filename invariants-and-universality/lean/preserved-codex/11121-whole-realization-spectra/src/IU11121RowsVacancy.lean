import IU11121RowsSynchronized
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


def RootRow (V : ZFCModel.{0}) (d a : V.obj) :=
  ∃ r t, V.mem r d ∧ a = V.ordered r t

def FixedInput (V : ZFCModel.{0}) (ω o h a : V.obj) :=
  ∃ n u, V.mem n ω ∧ u = V.ordered o n ∧ V.atPair h u a

theorem vacancy (sq : ProdSet V.toSets V.two V.omega j)
    (mh : V.Map h j k) (ih : V.InjOn h j) (off : OffRows V j h d)
    (ss : V.sub s k) (sm : V.AtMost s V.omega) :
    ∃ Y, V.sub Y k ∧ V.Equinum V.omega Y ∧
      (∀ a, V.mem a Y → ¬ RootRow V d a ∧ ¬ FixedInput V V.omega V.empty h a) ∧
      ∀ a, V.mem a s → ¬ RootRow V d a → ¬ FixedInput V V.omega V.empty h a → V.mem a Y := by
  have two : V.mem V.two V.omega :=
    V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  have c0 : V.InfiniteCard V.omega := ⟨V.omega_card,.inl rfl⟩
  have sj := prod_size c0 sq (sub_bound (V.omega_ord.1 _ two)) (V.refl_bound _)
  obtain ⟨A,eq,mem⟩ := bij_image (V := V) mh ih (show V.sub j j from fun _ m => m)
  have sub : V.sub A k := by
    intro a ma
    obtain ⟨i,mi,rfl⟩ := (mem _).mp ma
    exact (mh.2 _ mi).1
  obtain ⟨T,st,small,sT,aT⟩ := double_bound c0 ss sub sm (ZFCModel.trans (sym_bound eq) sj)
  obtain ⟨Y,hy⟩ := V.cut T (push d (push V.omega (push V.empty (V.env h))))
    (fun s => ¬ RootRow V (s 1) (s 0) ∧ ¬ FixedInput V (s 2) (s 3) (s 4) (s 0))
    (by unfold RootRow FixedInput; sets16410)
  have yt : V.sub Y T := fun _ m => ((hy _).mp m).1
  refine ⟨Y,fun _ m => st _ (yt _ m),antisymm ?_ (ZFCModel.trans (sub_bound yt) small),
    fun _ m => ((hy _).mp m).2,fun _ m a b => (hy _).mpr ⟨sT _ m,a,b⟩⟩
  obtain ⟨r,hr⟩ := V.relate V.omega Y (push V.one (V.env h))
    (fun a => ∃ z, z = V.ordered (a 2) (a 0) ∧ V.atPair (a 3) z (a 1)) (by sets16410)
  have mj (n) (mn : V.mem n V.omega) := (prod_mem sq).mpr
    ⟨(two_iff V.laws _).mpr (.inr rfl),mn⟩
  apply disjoint_codes hr
  · intro n mn
    refine ⟨_,(hy _).mpr ⟨aT _ ((mem _).mpr ⟨_,mj n mn,rfl⟩),?_,?_⟩,_,rfl,(mh.2 _ (mj n mn)).2⟩
    · rintro ⟨a,b,ma,eq⟩
      exact off _ (mj n mn) a b ma eq
    rintro ⟨i,u,mi,rfl,at'⟩
    have e := ih _ _ ((prod_mem sq).mpr ⟨(two_iff V.laws _).mpr (.inl rfl),mi⟩) (mj n mn)
      (map_at mh at')
    exact (one_ne V.laws).symm (ordered_inj (M := V) e).1
  rintro n m a mn mm _ ⟨_,rfl,en⟩ ⟨_,rfl,em⟩
  exact (ordered_inj (M := V) (ih _ _ (mj n mn) (mj m mm)
    ((map_at mh en).trans (map_at mh em).symm))).2

end
end IU11121.Spectra.FreshRows
