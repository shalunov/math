import IU11121RowsPairRead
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


theorem view_map {H : V.obj} (sx : Space V j x) (sy : Space V i y) (bu : Bundle V k i j H) :
    ∃ K D, V.Map K k D ∧ ∀ m, V.mem m k → Lens V j x i y (V.app H m) (V.app K m) := by
  obtain ⟨D,map⟩ := V.map_space x y
  obtain ⟨U,hU⟩ := V.relate k D (push H (push x (V.env i)))
    (fun z => ∃ h, V.atPair (z 2) (z 0) h ∧ ∀ r, V.mem r (z 3) →
      ∃ t, V.atPair (z 1) r t ∧ Copies V h r (z 4) t)
    (by unfold Copies;sets16410)
  have same (m) (hm : V.mem m k) (p) (mp : V.Map p x y) (r) (hr : V.mem r x) :=
    copies_iff (V := V) (bu.2.1 _ hm).1 ((sx _).mp hr) ((sy _).mp (mp.2 _ hr).1)
      (fun _ h => h) (fun _ h => ((bu.2.1 _ hm).1.2 _ h).1)
  obtain ⟨_,mh⟩ := bu.1
  obtain ⟨K,mK,ev⟩ := select hU (by
    intro m hm
    obtain ⟨p,mp,vp⟩ := project_map sx sy (bu.2.1 _ hm).1
    exact ⟨p,(map _).mpr mp,_,(mh.2 _ hm).2,fun r hr =>
      ⟨_,(mp.2 _ hr).2,(same m hm p mp r hr).mpr (vp _ hr)⟩⟩)
  refine ⟨K,D,mK,?_⟩
  intro m hm
  have mp := (map _).mp (mK.2 _ hm).1
  refine ⟨(bu.2.1 _ hm).1,(bu.2.1 _ hm).2,mp,?_⟩
  intro r hr
  obtain ⟨w,hw,tw⟩ := ev _ hm
  obtain ⟨t,ht,cp⟩ := tw _ hr
  apply (same m hm _ mp r hr).mp
  change V.atPair H m w at hw
  rw [map_at mh hw,map_at mp ht]
  exact cp

theorem many_pull (mK : V.Map K k D) (maps : ∀ m, V.mem m k → Meas V.toSets x b y c (V.app K m))
    (mA : V.Map A I c) :
    ∃ Z U, V.Map Z k U ∧ ∀ m, V.mem m k → V.Map (V.app Z m) I b ∧
      ∀ j, V.mem j I → Pre V.toSets x (V.app K m) (V.app A j) (V.app (V.app Z m) j) := by
  obtain ⟨U,sp⟩ := V.map_space I b
  obtain ⟨T,hT⟩ := V.relate k U (push K (push I (push A (V.env x))))
    (fun z => ∃ w, V.atPair (z 2) (z 0) w ∧ ∀ i, V.mem i (z 3) →
      ∃ u v, V.atPair (z 4) i u ∧ V.atPair (z 1) i v ∧ Pull V (z 5) w u v)
    (by unfold Pull;sets16410)
  obtain ⟨Z,mZ,ev⟩ := select hT (by
    intro m hm
    have meas := maps m hm
    obtain ⟨p,mp,pre⟩ := gather meas.1 mA (fun i hi => meas.2 _ (mA.2 _ hi).1)
    exact ⟨p,(sp _).mpr mp,_,(mK.2 _ hm).2,fun i hi =>
      ⟨_,_,(mA.2 _ hi).2,(mp.2 _ hi).2,(pull_iff meas.1).mpr (pre _ hi)⟩⟩)
  refine ⟨Z,U,mZ,?_⟩
  intro m hm
  have mp := (sp _).mp (mZ.2 _ hm).1
  refine ⟨mp,?_⟩
  intro i hi
  obtain ⟨w,hw,tw⟩ := ev _ hm
  obtain ⟨u,v,hu,hv,pre⟩ := tw _ hi
  apply (pull_iff (maps _ hm).1).mp
  change V.atPair K m w at hw
  change V.atPair A i u at hu
  rw [map_at mK hw,map_at mA hu,map_at mp hv]
  exact pre

end
end IU11121.Spectra.FreshRows
