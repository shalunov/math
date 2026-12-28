import IU11121RowsUniversalNull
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


theorem interval_rays (bi : BorelI V.toSets i b) : IU11122.Rays V i b := by
  have sig := bi.2.1
  refine ⟨sig,?_,?_⟩
  · rintro e ⟨q,h⟩
    obtain ⟨w,mw,hw⟩ := complement_query bi q
    apply sig.2.2.1 _ _ _ sig.2.1 mw
    intro x
    rw [h,hw]
    tauto
  intro c sc gen
  apply bi.2.2.2 c sc
  rintro a ⟨t,mt,ray⟩
  obtain ⟨Q,f,rq,mf,onto⟩ := IU11122.ratio_codes V
  have query (q) : IU11122.Observed V i c (fun x => V.mem q x) := by
    obtain ⟨w,hw⟩ := V.cut i (V.env q) (fun z => V.mem (z 1) (z 0)) (by sets16410)
    exact ⟨_,gen _ ⟨q,hw⟩,fun _ m => (hw _).trans (and_iff_right m)⟩
  let rel : IU16410.CohenRealization.GroundRelation V := fun s q x => V.mem q (s 0) ∧ ¬ V.mem q x
  have dr : IU16410.CohenRealization.InternallyCodedRelation V rel := fun idx q x =>
    (D.atom V q (idx 0)).both (D.neg (D.atom V q x))
  obtain ⟨u,mu,ev⟩ := IU11122.obs_some sc (Y := Q) ⟨_,mf,onto⟩ dr (V.env t)
    (fun q _ => IU11122.obs_and sc (IU11122.obs_const sc (V.mem q t)) (IU11122.obs_not sc (query q)))
  have eq : a = u := by
    apply V.laws.ext
    intro x
    rw [ray]
    by_cases mx : V.mem x i
    · rw [and_iff_right mx,ev x mx,cut_strict (interval_cut bi.1 mx) (interval_cut bi.1 mt)]
      exact ⟨fun ⟨q,m,h⟩ => ⟨_,(rq _).mpr (((interval_cut bi.1 mt).2.1 _ m).1),m,h⟩,
        fun ⟨_,_,m⟩ => ⟨_,m⟩⟩
    exact iff_of_false (fun h => mx h.1) (fun h => mx (event_subset sc mu _ h))
  exact eq.symm ▸ mu

theorem unscale_meas (bi : BorelI V.toSets i b)
    (iso : IU11122.SignedMaps V S i f g) (rc : IU11122.Rays V S c) :
    Meas V.toSets i b S c g := by
  apply IU11122.ray_meas bi.2.1 rc iso.inverse
  intro s
  by_cases sq : IU11122.SignedQ V s
  · obtain ⟨q,h⟩ := sq.rise
    exact IU11122.obs_congr (IU11122.obs_ray (interval_rays bi) q) fun x mx =>
      (IU11122.psi_test (IU11122.normalized_interval iso.interval mx)
        (iso.unscale x mx) h.bridge).symm
  exact IU11122.obs_congr (IU11122.obs_const bi.2.1 False) fun x mx =>
    iff_of_false id (fun m => sq ((((iso.signed _).mp (iso.inverse.2 _ mx).1).2.2.1 _ m).1))

end
end IU11121.Spectra.FreshRows
