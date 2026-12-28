import IU11121RowsDescent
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


theorem interval_standard (lb : Leb V.toSets i b μ) : Standard V.toSets i b i b := by
  have sig := lb.2.1.1
  obtain ⟨h,mh,idn⟩ := same_map sig
  refine ⟨fun eq => probability_full lb.2.1 (eq.symm ▸ lb.2.1.2.2.2.1),sig,i,h,
    sig.2.1,fun _ m => m,mh.1,fun x y mx my e => (idn _ mx).symm.trans (e.trans (idn _ my)),
    fun x mx => ⟨_,mx,idn _ mx⟩,?_⟩
  intro s
  have pre (t) (mt : V.mem t b) : Pre V.toSets i h t t := by
    intro x
    refine ⟨fun m => ⟨event_subset sig mt _ m,by rw [idn _ (event_subset sig mt _ m)];exact m⟩,?_⟩
    rintro ⟨mx,m⟩
    rwa [idn _ mx] at m
  refine ⟨fun m => ⟨_,m,pre _ m⟩,?_⟩
  rintro ⟨t,mt,p⟩
  exact (show t = s from V.laws.ext _ _ fun x => (pre _ mt x).trans (p x).symm) ▸ mt

theorem generator_map (bi : BorelI V.toSets i b) (mf : V.Map f V.omega (V.power i)) :
    ∃ g, V.Map g i i ∧ ∀ n, V.mem n V.omega →
      ∃ v, V.mem v b ∧ Pre V.toSets i g v (V.app f n) := by
  obtain ⟨R,hR⟩ := V.relate i (V.power V.omega) (push f (V.env V.omega))
    (fun z => ∀ n, V.mem n (z 1) ↔ V.mem n (z 3) ∧ ∃ t, V.atPair (z 2) n t ∧ V.mem (z 0) t)
    (by int16410)
  obtain ⟨A,mA,ev⟩ := select hR (by
    intro x _
    obtain ⟨w,hw⟩ := V.cut V.omega (push f (V.env x))
      (fun z => ∃ t, V.atPair (z 1) (z 0) t ∧ V.mem (z 2) t) (by int16410)
    exact ⟨w,(V.laws.power_spec _ _).mpr fun _ m => ((hw _).mp m).1,hw⟩)
  obtain ⟨S,h,k,iso⟩ := IU11122.signed_maps bi.1
  obtain ⟨_,dy⟩ := IU11122.make_dyadic V
  obtain ⟨β,c,E,H,ch⟩ := IU11122.real_chart dy iso.signed
  obtain ⟨_,mm,read⟩ := IU11122.compose_internal mA ch.1.1
  obtain ⟨g,mg,eg⟩ := IU11122.compose_internal mm iso.forward
  obtain ⟨L,mL,el⟩ := measurable_follow (unscale_meas bi iso ch.2.2.2.1) ch.2.2.2.2.2
  have back (x) (mx : V.mem x i) : V.app L (V.app g x) = V.app A x := by
    rw [el _ (mg.2 _ mx).1,eg _ mx,iso.left ((iso.signed _).mp (mm.2 _ mx).1),read _ mx]
    exact ch.2.1.2.1 _ ((V.laws.power_spec _ _).mp (mA.2 _ mx).1)
  refine ⟨_,mg,?_⟩
  intro n mn
  obtain ⟨u,mu,ru⟩ := IU11122.obs_ray ch.2.2.1 n
  obtain ⟨v,mv,pv⟩ := mL.2 _ mu
  refine ⟨_,mv,?_⟩
  intro x
  by_cases mx : V.mem x i
  case neg =>
    exact iff_of_false (fun m => mx ((V.laws.power_spec _ _).mp (mf.2 _ mn).1 _ m))
      (fun m => mx m.1)
  change ∀ x, V.mem x i → ∀ j, V.mem j (V.app A x) ↔ V.mem j V.omega ∧ ∃ t, V.atPair f j t ∧ V.mem x t at ev
  rw [and_iff_right mx,pv,and_iff_right (mg.2 _ mx).1,back _ mx,ru _ (mA.2 _ mx).1]
  change _ ↔ V.mem n (V.app A x)
  rw [ev _ mx n]
  exact ⟨fun m => ⟨mn,_,(mf.2 _ mn).2,m⟩,fun ⟨_,t,h,m⟩ => by rw [map_at mf h];exact m⟩

end
end IU11121.Spectra.FreshRows
