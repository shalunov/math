import IU11121RowsRepresentatives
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


theorem countable_event (bi : BorelI V.toSets i b) (std : Standard V.toSets i b y c)
    (sy : V.sub s y) (small : V.AtMost s V.omega) (pr : Probability V.toSets y c ν) :
    V.mem s c ∧ (V.app ν s ≠ V.empty →
      ∃ z, V.mem z s ∧ V.app ν (V.singleton z) ≠ V.empty) := by
  by_cases emp : s = V.empty
  · subst s
    exact ⟨sigma_empty pr.1,fun h => (h pr.2.2.2.1).elim⟩
  obtain ⟨g,mg,onto⟩ := onto_of_small small (inhabited_of_ne emp)
  obtain ⟨T,hT⟩ := V.relate V.omega c (V.env g)
    (fun u => ∃ z, V.atPair (u 2) (u 0) z ∧ ∀ t, V.mem t (u 1) ↔ t = z) (by sets16410)
  obtain ⟨f,mf,ev⟩ := select hT (fun n mn => ⟨_,
    standard_singleton bi std (sy _ (mg.2 _ mn).1),_,(mg.2 _ mn).2,singleton_iff V.laws _⟩)
  have eq (n) (mn : V.mem n V.omega) : V.app f n = V.singleton (V.app g n) := by
    obtain ⟨z,hz,v⟩ := ev n mn
    change V.atPair g n z at hz
    rw [map_at mg hz]
    exact V.laws.ext _ _ fun t => (v t).trans (singleton_iff V.laws _ _).symm
  have un : UnionSeq V.toSets f s := by
    intro z
    constructor
    · intro mz
      obtain ⟨n,mn,rfl⟩ := onto z mz
      exact ⟨_,mn,by rw [eq n mn,singleton_iff V.laws]⟩
    rintro ⟨n,mn,hz⟩
    rw [eq n mn,singleton_iff V.laws] at hz
    exact hz.symm ▸ (mg.2 _ mn).1
  refine ⟨pr.1.2.2.2 _ _ mf un,fun pos => ?_⟩
  by_contra no
  apply pos
  refine (null_sequence pr mf ?_ un).2
  intro n mn
  rw [eq _ mn]
  exact Classical.byContradiction fun h => no ⟨_,(mg.2 _ mn).1,h⟩

theorem atom_in_event (bi : BorelI V.toSets i b) (std : Standard V.toSets i b y c)
    (pr : Probability V.toSets y c ν) (pure' : Pure V.toSets y ν)
    (ma : V.mem a c) (pos : V.app ν a ≠ V.empty) :
    ∃ z, V.mem z a ∧ V.app ν (V.singleton z) ≠ V.empty := by
  obtain ⟨s,sy,sm,full⟩ := pure'
  have ms := (countable_event bi std sy sm pr).1
  have zero := (complement_zero_iff pr ms).mpr (same_unit full pr.2.2.2.2.1)
  have al := sigma_field pr.1
  have sub : V.sub (meetE V a s) s := fun _ m => ((onM _ _ _ _).mp m).2
  have high : V.app ν (meetE V a s) ≠ V.empty := by
    intro z
    apply pos
    apply split_null V.laws pr ma (inM al ma ms) z
    intro v mv dif
    have le : V.sub v (omitE V y s) := by
      intro t mt
      obtain ⟨m,n⟩ := (dif _).mp mt
      exact (onO _ _ _ _).mpr ⟨field_sub al ma _ m,fun h => n ((onM _ _ _ _).mpr ⟨m,h⟩)⟩
    have k := IU11122.measure_mono pr mv (inO al al.2.1 ms) le
    rw [zero] at k
    exact empty_bound k
  obtain ⟨z,mz,hz⟩ := (countable_event bi std (join_sub sub sy)
    (ZFCModel.trans (sub_bound sub) sm) pr).2 high
  exact ⟨_,((onM _ _ _ _).mp mz).1,hz⟩

end
end IU11121.Spectra.FreshRows
