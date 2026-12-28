import IU11121RowsFreshChoice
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


theorem distinct_choices (card : V.Card k) (sm : V.AtMost A k)
    (big : ∀ a, V.mem a A → ∃ S, V.sub S i ∧ V.AtMost k S ∧ ∀ x, V.mem x S → V.atPair L a x) :
    ∃ h, V.Map h A i ∧ V.InjOn h A ∧ ∀ a, V.mem a A → V.atPair L a (V.app h a) := by
  obtain ⟨m,mm,inj⟩ := sm
  obtain ⟨r,funct,good,mx⟩ := grow_choice (V := V) A i m L
  have total (a) (ma : V.mem a A) : ∃ x, V.atPair r a x := by
    by_contra no
    obtain ⟨B,hB⟩ := V.cut A (V.env r)
      (fun z => ¬ ∃ x, V.atPair (z 1) (z 0) x) (by sets16410)
    have sub : V.sub B A := fun _ m => ((hB _).mp m).1
    obtain ⟨C,cb,⟨u,mu⟩,first⟩ := min_fiber card.1 mm sub ⟨a,(hB _).mpr ⟨ma,no⟩⟩
    have ua := sub _ (cb _ mu)
    obtain ⟨S,si,large,e⟩ := big _ ua
    obtain ⟨x,sx,unused⟩ := unused_choice card mm inj ua large funct
    apply ((hB _).mp (cb _ mu)).2
    apply mx u x ua (si _ sx)
    refine ⟨e _ sx,fun b mb bu => ?_⟩
    have before : ∃ y, V.atPair r b y := by
      by_contra bad
      exact (first _ _ mu ((hB _).mpr ⟨mb,bad⟩)).2 ((early_iff mm mb ua).mp bu)
    obtain ⟨y,by'⟩ := before
    exact ⟨y,by',fun eq => unused _ mb bu (eq.symm ▸ by')⟩
  obtain ⟨T,hT⟩ := V.relate A i (V.env r)
    (fun z => V.atPair (z 2) (z 0) (z 1)) (by sets16410)
  obtain ⟨h,mh,rd⟩ := select hT (by
    intro a ma
    obtain ⟨x,ax⟩ := total _ ma
    exact ⟨_,(good _ _ ax).1,ax⟩)
  have fresh (a) (ma : V.mem a A) := (good a _ (rd _ ma)).2
  have sep (a b) (ma : V.mem a A) (mb : V.mem b A) (lt : V.mem (V.app m a) (V.app m b)) :
      V.app h b ≠ V.app h a := by
    obtain ⟨y,ay,ne⟩ := (fresh _ mb).2 _ ma ((early_iff mm ma mb).mpr lt)
    exact fun eq => ne (eq.trans (funct _ _ _ (rd _ ma) ay))
  refine ⟨_,mh,?_,fun a ma => (fresh _ ma).1⟩
  intro a b ma mb eq
  rcases card.1.2.2 _ _ (mm.2 _ ma).1 (mm.2 _ mb).1 with same|lt|lt
  · exact inj _ _ ma mb same
  · exact (sep _ _ ma mb lt eq.symm).elim
  exact (sep _ _ mb ma lt eq).elim

end
end IU11121.Spectra.FreshRows
