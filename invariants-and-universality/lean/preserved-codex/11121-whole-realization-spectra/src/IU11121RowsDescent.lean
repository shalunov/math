import IU11121RowsShadow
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


theorem shadow_add (p : Probability V.toSets S c ν) (full : FullRelation V L i S c ν)
    (ma : V.mem a c) (me : V.mem e c) (mt : V.mem t c)
    (dis : ∀ x y, V.atPair L x y → V.mem y a → ¬ V.mem y e)
    (un : ∀ x y, V.atPair L x y → (V.mem y t ↔ V.mem y a ∨ V.mem y e)) :
    Add V.toSets (V.app ν a) (V.app ν e) (V.app ν t) := by
  obtain ⟨r,dr⟩ := difference V.laws e a
  have mr := p.1.2.2.1 _ _ _ me ma dr
  obtain ⟨s,ms,cs⟩ := IU11122.prefix_event_pair p.1 ma mr
  have eq (x y) (xy : V.atPair L x y) : V.mem y e ↔ V.mem y r :=
    ⟨fun m => (dr _).mpr ⟨m,fun hit => dis _ _ xy hit m⟩,fun m => ((dr _).mp m).1⟩
  have val : V.app ν t = V.app ν s := by
    apply shadow_eq p full mt ms
    intro x y h
    rw [un _ _ h,cs,eq _ _ h]
  rw [val,shadow_eq p full me mr eq]
  exact p.2.2.2.2.2.1 _ _ _ ma mr (fun _ m n => ((dr _).mp n).2 m) cs

theorem shadow_probability (sig : Sigma V.toSets i b) (p : Probability V.toSets S c ν)
    (full : FullRelation V L i S c ν) (mh : V.Map h b c)
    (ev : ∀ a, V.mem a b → Shadow V L a (V.app h a)) :
    ∃ μ, Probability V.toSets i b μ ∧ ∀ a e, V.mem a b → V.mem e c → Shadow V L a e →
      V.app μ a = V.app ν e := by
  obtain ⟨T,mν⟩ := p.2.1
  obtain ⟨μ,mm,read⟩ := IU11122.compose_internal mh mν
  have val (a e) (ma : V.mem a b) (me : V.mem e c) (ae : Shadow V L a e) :
      V.app μ a = V.app ν e :=
    (read _ ma).trans (shadow_eq p full (mh.2 _ ma).1 me fun x y xy =>
      (ev a ma x y xy).symm.trans (ae _ _ xy))
  refine ⟨_,⟨sig,⟨_,mm⟩,?_,?_,?_,?_,?_⟩,val⟩
  · intro a ma
    rw [read _ ma]
    exact p.2.2.1 _ (mh.2 _ ma).1
  · exact (val _ _ (sigma_empty sig) (sigma_empty p.1) (fun _ _ _ =>
      iff_of_false (V.laws.empty_spec _) (V.laws.empty_spec _))).trans p.2.2.2.1
  · have eq := val _ _ sig.2.1 p.1.2.1 (fun x y xy => iff_of_true (full.1 _ _ xy).1 (full.1 _ _ xy).2)
    rw [eq]
    exact p.2.2.2.2.1
  · intro a e t ma me dis un
    have mt := sigma_cup sig ma me un
    rw [read _ ma,read _ me,read _ mt]
    apply shadow_add p full (mh.2 _ ma).1 (mh.2 _ me).1 (mh.2 _ mt).1
    · exact fun x y xy m n => dis x ((ev _ ma _ _ xy).mpr m) ((ev _ me _ _ xy).mpr n)
    intro x y xy
    rw [← ev _ ma _ _ xy,← ev _ me _ _ xy,← ev _ mt _ _ xy,un]
  intro f a mf inc un q
  have ma := sig.2.2.2 _ _ mf un
  obtain ⟨g,mg,eq⟩ := IU11122.compose_internal mf mh
  obtain ⟨u,mu,ug⟩ := union_event p.1 mg
  obtain ⟨w,pref,initial⟩ := IU11122.measurable_prefixes p.1 mg
  have row (n) (mn : V.mem n V.omega) : Shadow V L (V.app f n) (V.app g n) := by
    rw [eq _ mn]
    exact ev _ (mf.2 _ mn).1
  rw [val _ _ ma mu (shadow_union mf ev eq un ug)]
  constructor
  · intro m
    obtain ⟨n,mn,hit⟩ := (p.2.2.2.2.2.2 _ _ pref.1 pref.increasing (pref.union mg ug) _).mp m
    refine ⟨_,mn,?_⟩
    rw [val _ _ (mf.2 _ mn).1 (mg.2 _ mn).1 (row _ mn)]
    refine shadow_le p full (pref.1.2 _ mn).1 (mg.2 _ mn).1 ?_ _ hit
    intro x y xy mem
    obtain ⟨j,jn,mj⟩ := (initial n mn y).mp mem
    have jw := V.omega_ord.1 _ mn _ jn
    exact (row _ mn _ _ xy).mp (inc_all mf inc mn jn _ ((row _ jw _ _ xy).mpr mj))
  rintro ⟨n,mn,hit⟩
  rw [val _ _ (mf.2 _ mn).1 (mg.2 _ mn).1 (row _ mn)] at hit
  exact IU11122.measure_mono p (mg.2 _ mn).1 mu (fun _ m => (ug _).mpr ⟨_,mn,m⟩) q hit

end
end IU11121.Spectra.FreshRows
