import IU11121RowsVacancy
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


theorem wire_second (sq : ProdSet V.toSets V.two V.omega j)
    (mh : V.Map h j k) (ih : V.InjOn h j) (off : OffRows V j h d)
    (ss : V.sub s k) (sm : V.AtMost s V.omega) :
    ∃ q, V.Map q j k ∧ V.InjOn q j ∧ OffRows V j q d ∧
      (∀ n, V.mem n V.omega → V.app q (V.ordered V.empty n) = V.app h (V.ordered V.empty n)) ∧
      ∀ a, V.mem a s → ¬ RootRow V d a → ∃ z, V.mem z j ∧ V.app q z = a := by
  obtain ⟨Y,yk,⟨g,mg,ig,og⟩,fresh,cover⟩ := vacancy sq mh ih off ss sm
  have left (n) (mn : V.mem n V.omega) :=
    (prod_mem sq).mpr ⟨(two_iff V.laws _).mpr (.inl rfl),mn⟩
  have right (n) (mn : V.mem n V.omega) :=
    (prod_mem sq).mpr ⟨(two_iff V.laws _).mpr (.inr rfl),mn⟩
  obtain ⟨r,hr⟩ := V.relate j k (push V.empty (push V.one (push h (V.env g))))
    (fun a => ∃ n, (a 0 = V.ordered (a 2) n ∧ V.atPair (a 4) (a 0) (a 1)) ∨
      (a 0 = V.ordered (a 3) n ∧ V.atPair (a 5) n (a 1))) (by sets16410)
  obtain ⟨q,mq,val⟩ := select hr (by
    intro a ma
    obtain ⟨v,n,mv,mn,rfl⟩ := (sq _).mp ma
    rcases (two_iff V.laws _).mp mv with rfl|rfl
    · exact ⟨_,(mh.2 _ ma).1,n,.inl ⟨rfl,(mh.2 _ ma).2⟩⟩
    exact ⟨_,yk _ (mg.2 _ mn).1,n,.inr ⟨rfl,(mg.2 _ mn).2⟩⟩)
  have l (n) (mn : V.mem n V.omega) :
      V.app q (V.ordered V.empty n) = V.app h (V.ordered V.empty n) := by
    obtain ⟨i,h|h⟩ := val _ (left n mn)
    · exact (map_at mh h.2).symm
    exact ((one_ne V.laws).symm (ordered_inj (M := V) h.1).1).elim
  have r' (n) (mn : V.mem n V.omega) :
      V.app q (V.ordered V.one n) = V.app g n := by
    obtain ⟨i,h|h⟩ := val _ (right n mn)
    · exact (one_ne V.laws (ordered_inj (M := V) h.1).1).elim
    obtain rfl := (ordered_inj (M := V) h.1).2
    exact (map_at mg h.2).symm
  have diff (n m) (mn : V.mem n V.omega) (mm : V.mem m V.omega) :
      V.app h (V.ordered V.empty n) ≠ V.app g m := by
    intro e
    exact (fresh _ (mg.2 _ mm).1).2 ⟨n,_,mn,rfl,e ▸ (mh.2 _ (left n mn)).2⟩
  refine ⟨q,mq,?_,?_,l,?_⟩
  · intro a b ma mb
    obtain ⟨v,n,mv,mn,rfl⟩ := (sq _).mp ma
    obtain ⟨w,m,mw,mm,rfl⟩ := (sq _).mp mb
    rcases (two_iff V.laws _).mp mv with rfl|rfl <;> rcases (two_iff V.laws _).mp mw with rfl|rfl
    · rw [l n mn,l m mm]
      exact ih _ _ ma mb
    · rw [l n mn,r' m mm]
      exact fun e => (diff n m mn mm e).elim
    · rw [r' n mn,l m mm]
      exact fun e => (diff m n mm mn e.symm).elim
    rw [r' n mn,r' m mm]
    exact fun e => congrArg (V.ordered V.one) (ig _ _ mn mm e)
  · intro a ma m v md
    obtain ⟨w,n,mw,mn,rfl⟩ := (sq _).mp ma
    rcases (two_iff V.laws _).mp mw with rfl|rfl
    · rw [l _ mn]
      exact off _ ma _ _ md
    rw [r' _ mn]
    exact fun e => (fresh _ (mg.2 _ mn).1).1 ⟨m,v,md,e⟩
  intro a ma no
  by_cases hit : FixedInput V V.omega V.empty h a
  · obtain ⟨n,_,mn,rfl,e⟩ := hit
    exact ⟨_,left _ mn,(l _ mn).trans (map_at mh e)⟩
  obtain ⟨m,mm,rfl⟩ := og a (cover _ ma no hit)
  exact ⟨_,right _ mm,r' _ mm⟩

end
end IU11121.Spectra.FreshRows
