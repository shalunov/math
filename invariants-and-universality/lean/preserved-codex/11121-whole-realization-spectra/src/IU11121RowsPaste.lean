import IU11121RowsAvailability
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


theorem paste_measurable (sig : Sigma V.toSets i b)
    (ma : V.mem a b) (mf : Meas V.toSets i b y c f) (mg : Meas V.toSets i b y c g) :
    ∃ h, Meas V.toSets i b y c h ∧ (∀ x, V.mem x a → V.app h x = V.app f x) ∧
      ∀ x, V.mem x i → ¬ V.mem x a → V.app h x = V.app g x := by
  obtain ⟨T,hT⟩ := V.relate i y (push a (push f (V.env g)))
    (fun z => (V.mem (z 0) (z 2) ∧ V.atPair (z 3) (z 0) (z 1)) ∨
      (¬ V.mem (z 0) (z 2) ∧ V.atPair (z 4) (z 0) (z 1))) (by sets16410)
  obtain ⟨h,mh,ev⟩ := select hT (by
    intro x mx
    by_cases m : V.mem x a
    · exact ⟨_,(mf.1.2 _ mx).1,.inl ⟨m,(mf.1.2 _ mx).2⟩⟩
    exact ⟨_,(mg.1.2 _ mx).1,.inr ⟨m,(mg.1.2 _ mx).2⟩⟩)
  have left (x) (m : V.mem x a) : V.app h x = V.app f x :=
    (map_at mf.1 (((ev _ (event_subset sig ma _ m)).resolve_right (fun k => k.1 m)).2)).symm
  have right (x) (mx : V.mem x i) (m : ¬ V.mem x a) : V.app h x = V.app g x :=
    (map_at mg.1 (((ev _ mx).resolve_left (fun k => m k.1)).2)).symm
  refine ⟨_,⟨mh,?_⟩,left,right⟩
  intro u mu
  obtain ⟨t,mt,pt⟩ := mf.2 _ mu
  obtain ⟨s,ms,ps⟩ := mg.2 _ mu
  have al := sigma_field sig
  refine ⟨_,inJ al (inM al ma mt) (inO al ms ma),?_⟩
  intro x
  rw [onJ,onM,onO,pt,ps]
  by_cases m : V.mem x a
  · rw [left _ m]
    tauto
  by_cases mx : V.mem x i
  · rw [right _ mx m]
    tauto
  tauto

theorem paste_parts (pr : Probability V.toSets i b μ) (ma : V.mem a b) (ms : V.mem s b)
    (dis : Disjoint V.toSets a s)
    (ph : Part V i b μ y c f h a) (pg : Part V i b μ y c f g s) :
    ∃ l, Part V i b μ y c f l (joinE V a s) ∧
      (∀ x, V.mem x a → V.app l x = V.app h x) ∧
      ∀ x, V.mem x s → V.app l x = V.app g x := by
  obtain ⟨l,ml,left,off⟩ := paste_measurable pr.1 ma ph.1 pg.1
  have right (x) (mx : V.mem x s) := off x (event_subset pr.1 ms _ mx) (fun m => dis _ m mx)
  refine ⟨l,⟨ml,?_⟩,left,right⟩
  intro t mt bound diff
  have al := sigma_field pr.1
  have z := ph.2 _ (inM al mt ma) (fun _ m => ((onM _ _ _ _).mp m).2) (by
    intro x mx
    obtain ⟨l,r⟩ := (onM _ _ _ _).mp mx
    rw [← left _ r]
    exact diff _ l)
  apply split_null V.laws pr mt (inM al mt ma) z
  intro u mu cut
  have us : V.sub u s := by
    intro x mx
    obtain ⟨m,no⟩ := (cut _).mp mx
    exact ((onJ _ _ _ _).mp (bound _ m)).resolve_left fun h => no ((onM _ _ _ _).mpr ⟨m,h⟩)
  apply pg.2 _ mu us
  intro x mx
  rw [← right _ (us _ mx)]
  exact diff _ ((cut _).mp mx).1

end
end IU11121.Spectra.FreshRows
