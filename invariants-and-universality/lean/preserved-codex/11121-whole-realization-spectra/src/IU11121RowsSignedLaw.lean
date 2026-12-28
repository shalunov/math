import IU11121RowsSignedBorel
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


theorem signed_law (lb : Leb V.toSets i b μ) (iso : IU11122.SignedMaps V S i f g)
    (rc : IU11122.Rays V S c) :
    ∃ ν, IU11122.SignedRayLaw V S c ν ∧ IU11122.PushLaw V i b μ c g ν := by
  have mg := unscale_meas lb.1 iso rc
  obtain ⟨ν,p,pushν⟩ := IU11122.push_probability lb.2.1 rc.1 mg
  refine ⟨ν,⟨p,?_⟩,pushν⟩
  intro s sq
  obtain ⟨_,_,law⟩ := IU11122.signed_ray_probability iso.signed rc
  obtain ⟨A,B,ha,hb,lt,rise,E,me,read,_⟩ := law s sq
  refine ⟨A,B,ha,hb,lt,rise,E,me,read,?_⟩
  obtain ⟨u,mu,pre⟩ := mg.2 _ me
  have eq (x) : V.mem x u ↔ V.mem x i ∧ ¬ V.mem (frac A B) x := by
    rw [pre]
    refine and_congr_right fun mx => ?_
    rw [read,and_iff_right (mg.1.2 _ mx).1,
      IU11122.psi_test (IU11122.normalized_interval iso.interval mx) (iso.unscale _ mx) rise.bridge]
  have q := (lb.2.1.2.2.2.2.1 _).mpr rise.valid.2
  have cut := lb.2.1.2.2.1 _ lb.2.1.1.2.1
  intro r
  rw [pushν _ _ me mu pre,rejected_mass lb mu eq]
  exact ⟨fun h => ⟨(cut.2.1 _ h.1).1,h.2 q⟩,fun h => ⟨cut.2.2 _ _ h.1 q h.2,fun _ => h.2⟩⟩

theorem line_continuous_meas (hs : ∀ y, V.mem y S ↔ IU11122.SignedCut V y)
    (rc : IU11122.Rays V S c) (cont : IU11122.LineContinuous V S g) :
    Meas V.toSets S c S c g := by
  apply IU11122.ray_meas rc.1 rc cont.1
  intro q
  by_cases sq : IU11122.SignedQ V q
  case neg =>
    exact IU11122.obs_congr (IU11122.obs_const rc.1 False) fun x mx =>
      iff_of_false id fun hit => sq ((((hs _).mp (cont.1.2 _ mx).1).2.2.1 _ hit).1)
  obtain ⟨u,hu⟩ := V.cut S (push g (V.env q))
    (fun s => ∃ y, V.atPair (s 1) (s 0) y ∧ V.mem (s 2) y) (by int16410)
  have read (x) (mx : V.mem x S) : V.mem x u ↔ V.mem q (V.app g x) := by
    refine (hu _).trans ((and_iff_right mx).trans ?_)
    exact ⟨fun ⟨y,eq,h⟩ => by rw [map_at cont.1 (show V.atPair g x y from eq)];exact h,
      fun h => ⟨_,(cont.1.2 _ mx).2,h⟩⟩
  have op : IU11122.OpenOnLine V S u := by
    intro x mx m
    obtain ⟨l,r,lr,hit,sub⟩ := (cont.2 q sq).1 _ mx ((read _ mx).mp m)
    exact ⟨l,r,lr,hit,fun _ my h => (read _ my).mpr (sub _ my h)⟩
  obtain ⟨_,_,book⟩ := IU11122.open_book rc
  obtain ⟨_,_,run⟩ := IU11122.open_realization rc book (fun _ h => ((hu _).mp h).1) op
  exact ⟨u,run.measured,read⟩

end
end IU11121.Spectra.FreshRows
