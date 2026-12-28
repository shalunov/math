import IU11121RowsCountSlices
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


theorem dense_hits (pr : Probability V.toSets p d ν) {X₀ : V.obj → Prop}
    (hv : X₀ ν) (dense : DenseExtreme V.toSets d X₀)
    (ma : V.mem a d) (pos : V.app ν a ≠ V.empty) :
    ∃ η, Extreme V.toSets d X₀ η ∧ V.app η a ≠ V.empty := by
  have sub : V.sub (V.singleton a) d := fun z m => ((singleton_iff V.laws a z).mp m).symm ▸ ma
  obtain ⟨η,ex,near⟩ := dense _ hv _ _ sub (fin_single V a) (pr.2.2.1 _ ma) pos
  refine ⟨_,ex,fun zero => ?_⟩
  obtain ⟨u,_,ad,_,lt,_⟩ := near a ((singleton_iff V.laws _ _).mpr rfl)
  rw [zero] at ad
  rcases ad with h|h|h
  · exact lt.2 h.2
  · exact pos h.1
  exact h.1 rfl

theorem governing_hull (bi : BorelI V.toSets i b)
    (pr : Product V.toSets i b i b p d) (go : GovernsGraph V i b μ p d F ν)
    (dense : DenseExtreme V.toSets d (Graph V.toSets i b i p d μ F)) :
    ∃ a, V.mem a d ∧ SmallSlices V i a V.omega ∧ V.app ν (omitE V p a) = V.empty := by
  obtain ⟨A,cl,read⟩ := slices_closed pr.2.1 i
  obtain ⟨a,ha,maxa⟩ := maximal_event go.1.1 cl
  have al := sigma_field pr.2.1
  have ma := cl.1 _ ha
  have mc := inO al al.2.1 ma
  refine ⟨_,ma,((read _).mp ha).2,?_⟩
  by_contra pos
  obtain ⟨η,ex,high⟩ := dense_hits go.1.1 go.1 dense mc pos
  obtain ⟨u,mu,zero,thin⟩ := extreme_thin bi pr ex
  apply high
  apply split_null V.laws ex.1.1 mc mu zero
  intro z mz diff
  apply go.2 η ex.1 z mz
  refine maximal_off go.1.1 cl ha maxa ((read _).mpr ⟨mz,thin_small ?_⟩) ?_
  · have sub : V.sub z (omitE V p u) := by
      intro t mt
      obtain ⟨m,n⟩ := (diff _).mp mt
      exact (onO _ _ _ _).mpr ⟨((onO _ _ _ _).mp m).1,n⟩
    exact fun x y t mx my mt h k => thin x y t mx my mt (sub _ h) (sub _ k)
  · exact fun t m => ((onO _ _ _ _).mp ((diff t).mp m).1).2

end
end IU11121.Spectra.FreshRows
