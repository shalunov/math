import IU11121RowsFreePair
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


theorem single_bundle (mh : V.Map h V.omega j) (ih : V.InjOn h V.omega)
    (sub : V.sub s V.omega) :
    ∃ H, Bundle V s (V.singleton V.empty) j H ∧
      ∀ n, V.mem n s → V.app (V.app H n) V.empty = V.app h n := by
  obtain ⟨Y,sy⟩ := V.map_space (V.singleton V.empty) j
  obtain ⟨T,hT⟩ := V.relate s Y (push V.empty (V.env h))
    (fun z => ∃ x, V.atPair (z 3) (z 0) x ∧ V.atPair (z 1) (z 2) x) (by int16410)
  have em := (singleton_iff V.laws V.empty V.empty).mpr rfl
  obtain ⟨H,mH,ev⟩ := select hT (by
    intro n mn
    obtain ⟨mg,read⟩ := singleton_map V.laws V.empty (mh.2 _ (sub _ mn)).1
    have p := (mg.2 _ em).2
    rw [read] at p
    exact ⟨_,(sy _).mpr mg,_,(mh.2 _ (sub _ mn)).2,p⟩)
  have at' (n) (mn : V.mem n s) := (sy _).mp (mH.2 _ mn).1
  have val (n) (mn : V.mem n s) : V.app (V.app H n) V.empty = V.app h n := by
    obtain ⟨_,p,q⟩ := ev _ mn
    exact (map_at (at' n mn) q).trans (map_at mh p).symm
  refine ⟨H,⟨⟨_,mH⟩,fun n m => ⟨at' n m,fun x y mx my _ =>
    ((singleton_iff V.laws _ _).mp mx).trans ((singleton_iff V.laws _ _).mp my).symm⟩,?_⟩,val⟩
  intro n m x y mn mm mx my eq
  rw [(singleton_iff V.laws _ _).mp mx,(singleton_iff V.laws _ _).mp my,val _ mn,val _ mm] at eq
  exact ih _ _ (sub _ mn) (sub _ mm) eq

variable {U' : W.obj} {c₀ f₀ : V.obj}
variable (R : RandomOver V W k) (P₀ : Data V R.bits R.space R.events c₀ f₀ R.ν)
include P₀

theorem recurring_bits (arr : ArrayBit R U') (mh : V.Map h V.omega R.bits)
    (ih : V.InjOn h V.omega) (hv : V.mem v V.two) (hn : V.mem n V.omega) :
    ∃ t, V.mem t V.omega ∧ ¬ V.mem t n ∧ W.app U' (R.old (V.app h t)) = R.old v := by
  obtain ⟨s,ds⟩ := difference V.laws V.omega n
  have big : ¬ FiniteSet V s := by
    intro fs
    exact infinite_omega V (finite_union (finite_num V hn) fs
      (fun z => by rw [ds]; have h := V.omega_ord.1 n hn z; tauto))
  obtain ⟨H,bu,read⟩ := single_bundle mh ih (s := s) fun _ m => ((ds _).mp m).1
  obtain ⟨y,b',_,_,g',Q⟩ := Data.for_bits V (V.singleton V.empty)
  have em := (singleton_iff V.laws V.empty V.empty).mpr rfl
  have fu := finite_singleton V.laws em
  obtain ⟨ma,ea⟩ := singleton_map V.laws V.empty hv
  obtain ⟨d,hd,cy,_⟩ := cylinder Q.alg fu ma
  obtain ⟨dc,_,pos⟩ := cylinder_value Q.alg.1 Q.led fu ma cy Q.alg.1
  have pv : Positive V.toSets b' g' d := ⟨hd,by rwa [Q.same dc]⟩
  obtain ⟨t,mt,hit⟩ := bundle_hits Q R P₀ pv bu big
  obtain ⟨m,i⟩ := bu.2.1 _ mt
  obtain ⟨p,mp,rp⟩ := project_map P₀.alg.1 Q.alg.1 m
  refine ⟨t,((ds _).mp mt).1,((ds _).mp mt).2,?_⟩
  rw [← read _ mt,← ea]
  exact read_basic_forward Q R P₀ ⟨m,i,mp,rp⟩ arr fu ma cy hit _ em

end
end IU11121.Spectra.FreshRows
