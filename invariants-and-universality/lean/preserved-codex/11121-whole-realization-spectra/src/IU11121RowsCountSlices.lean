import IU11121RowsIntervalTransfer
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


def SmallSlices (V : ZFCModel.{0}) (i a ω₀ : V.obj) :=
  ∀ x, V.mem x i → ∃ s, V.sub s i ∧ V.AtMost s ω₀ ∧
    ∀ z, V.mem z i → V.atPair a x z → V.mem z s

theorem thin_small (h : ThinEvent V i a) : SmallSlices V i a V.omega := by
  intro x mx
  by_cases some : ∃ z, V.mem z i ∧ V.atPair a x z
  · obtain ⟨z,mz,hz⟩ := some
    exact ⟨V.singleton z,fun w m => ((singleton_iff V.laws _ _).mp m).symm ▸ mz,
      countable_one V z,fun w mw hw => (singleton_iff V.laws _ _).mpr (h x w z mx mw mz hw hz)⟩
  have nil (u) : V.sub V.empty u := fun _ m => (V.laws.empty_spec _ m).elim
  exact ⟨V.empty,nil _,sub_bound (M := V) (nil _),fun _ m h => (some ⟨_,m,h⟩).elim⟩

theorem slices_closed (sig : Sigma V.toSets p d) (i : V.obj) :
    ∃ A, UnionClosed V d A ∧ ∀ a, V.mem a A ↔ V.mem a d ∧ SmallSlices V i a V.omega := by
  obtain ⟨A,ev⟩ := V.cut d (push i (V.env V.omega))
    (fun z => SmallSlices V (z 1) (z 0) (z 2)) (by unfold SmallSlices; sets16410)
  have read (a) : V.mem a A ↔ V.mem a d ∧ SmallSlices V i a V.omega := ev _
  have sub : V.sub A d := fun _ m => ((read _).mp m).1
  refine ⟨A,⟨sub,(read _).mpr ⟨?_,thin_small (fun _ _ _ _ _ _ h =>
    (V.laws.empty_spec _ h).elim)⟩,?_⟩,read⟩
  · exact sig.2.2.1 p p _ sig.2.1 sig.2.1
      (fun z => iff_of_false (V.laws.empty_spec z) (fun h => h.2 h.1))
  intro f a mf un
  have fm : V.Map f V.omega d := ⟨mf.1,fun n m => ⟨sub _ (mf.2 n m).1,(mf.2 n m).2⟩⟩
  refine (read a).mpr ⟨sig.2.2.2 _ _ fm un,?_⟩
  intro x mx
  obtain ⟨T,hT⟩ := V.relate V.omega (V.power i) (push f (push V.omega (push x (V.env i))))
    (fun z => ∃ b, V.atPair (z 2) (z 0) b ∧ V.AtMost (z 1) (z 3) ∧
      ∀ t, V.mem t (z 5) → V.atPair b (z 4) t → V.mem t (z 1)) (by sets16410)
  obtain ⟨g,mg,hg⟩ := select hT (by
    intro n mn
    obtain ⟨s,si,sm,all⟩ := ((read _).mp (mf.2 n mn).1).2 _ mx
    exact ⟨s,(V.laws.power_spec _ _).mpr si,_,(mf.2 n mn).2,sm,all⟩)
  obtain ⟨s,sub,sm,cov⟩ := union_bound (V := V) ⟨V.omega_card,.inl rfl⟩ (fun _ m => m)
    mg (fun n mn => (hg n mn).choose_spec.2.1)
  refine ⟨s,sub,sm,?_⟩
  intro z mz m
  obtain ⟨n,mn,pair⟩ := (un _).mp m
  obtain ⟨u,fu,_,all⟩ := hg _ mn
  apply cov _ mn
  apply all z mz
  rw [← map_at mf fu]
  exact pair

end
end IU11121.Spectra.FreshRows
