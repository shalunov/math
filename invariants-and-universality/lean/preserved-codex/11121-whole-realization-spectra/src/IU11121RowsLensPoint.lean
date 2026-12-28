import IU11121RowsStreamRec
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


variable {U' : W.obj} {c₀ f₀ : V.obj}
variable (R : RandomOver V W k) (P₀ : Data V R.bits R.space R.events c₀ f₀ R.ν)
include P₀

theorem make_stream (arr : ArrayBit R U') (sq : ProdSet V.toSets V.two V.omega j)
    (mh : V.Map h j R.bits) (ih : V.InjOn h j) (hv : V.mem v V.two) :
    ∃ T, AxisStream R U' h v T := by
  obtain ⟨r,hr⟩ := V.relate V.omega R.bits (push h (V.env v))
    (fun s => ∃ u, u = V.ordered (s 3) (s 0) ∧ V.atPair (s 2) u (s 1)) (by sets16410)
  have mem (n) (mn : V.mem n V.omega) := (prod_mem sq).mpr ⟨hv,mn⟩
  obtain ⟨u,mu,ev⟩ := select hr (fun n mn =>
    ⟨_,(mh.2 _ (mem _ mn)).1,_,rfl,(mh.2 _ (mem _ mn)).2⟩)
  have eq (n) (mn : V.mem n V.omega) : V.app u n = V.app h (V.ordered v n) := by
    obtain ⟨_,rfl,p⟩ := ev _ mn
    exact (map_at mh p).symm
  have iu : V.InjOn u V.omega := by
    intro n m mn mm e
    rw [eq _ mn,eq _ mm] at e
    exact (ordered_inj (M := V) (ih _ _ (mem _ mn) (mem _ mm) e)).2
  have m := (lift_map R mu).1
  rw [lift_omega] at m
  obtain ⟨T,mT,read⟩ := IU11122.compose_internal m arr.1
  have val (n) (mn : V.mem n V.omega) : W.app T (R.old n) = W.app U' (R.old (V.app u n)) := by
    rw [read _ (by rw [← lift_omega R,lift_mem];exact mn),(lift_map R mu).2 _ mn]
  refine ⟨T,⟨mT,?_⟩,fun _ mn => (val _ mn).trans (congrArg (fun a => W.app U' (R.old a)) (eq _ mn))⟩
  intro t n mt mn
  obtain ⟨a,ma,rfl⟩ := (R.membership V.two _).mp ((lift_two R).symm ▸ mt)
  obtain ⟨b,mb,rfl⟩ := (R.membership V.omega _).mp ((lift_omega R).symm ▸ mn)
  obtain ⟨j,mj,out,hit⟩ := recurring_bits R P₀ arr mu iu ma mb
  exact ⟨R.old j,by rw [← lift_omega R,lift_mem];exact mj,
    fun l => out ((lift_mem R _ _).mp l),(val j mj).trans hit⟩

theorem lens_rank_pair {a b c f g l I : W.obj}
    (arr : ArrayBit R U') (sq : ProdSet V.toSets V.two V.omega j)
    (mh : V.Map h j R.bits) (ih : V.InjOn h j)
    (P : Data W W.omega a b c f g) (rank : Ranks W a b g l)
    (unit : OpenUnit W (W.app g a) I) :
    ∃ X Y, AxisStream R U' h V.empty X ∧ AxisStream R U' h V.one Y ∧
      SamplePoint R U' h I (W.app l X) (W.app l Y) := by
  obtain ⟨X,hX⟩ := make_stream R P₀ arr sq mh ih ((two_iff V.laws _).mpr (.inl rfl))
  obtain ⟨Y,hY⟩ := make_stream R P₀ arr sq mh ih ((two_iff V.laws _).mpr (.inr rfl))
  exact ⟨X,Y,hX,hY,(unit _).mpr (rank_inside P rank hX.1),(unit _).mpr (rank_inside P rank hY.1),
    ⟨_,P.full,unit⟩,_,_,_,_,_,_,_,_,P,rank,hX,hY,rfl,rfl⟩

end
end IU11121.Spectra.FreshRows
