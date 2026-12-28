import IU11121RowsPurePoints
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


theorem assigned_atoms (bi : BorelI V.toSets i b) (std : Standard V.toSets i b y c)
    (ker : Kernel V.toSets i b y c Q) (mh : V.Map h A i) (inj : V.InjOn h A)
    (assigned : ∀ a, V.mem a A → PositiveAtomAt V y Q a (V.app h a))
    (outside : ∀ x, V.mem x i → ¬ V.mem x r → Pure V.toSets y (V.app Q x)) :
    ∃ f, V.Map f i y ∧ (∀ a, V.mem a A → Hit V.toSets i f a) ∧
      ∀ x, V.mem x i → ¬ V.mem x r → V.app (V.app Q x) (V.singleton (V.app f x)) ≠ V.empty := by
  obtain ⟨T,hT⟩ := V.relate i y (push h (push r (push Q (V.env V.empty))))
    (fun z => (∀ a, V.atPair (z 2) a (z 0) → V.atPair a (z 0) (z 1)) ∧
      (¬ V.mem (z 0) (z 3) → ChoiceAtom V (z 4) (z 0) (z 1) (z 5)))
    (by unfold ChoiceAtom;sets16410)
  obtain ⟨f,mf,ev⟩ := select hT (by
    intro x mx
    by_cases used : ∃ a, V.atPair h a x
    · obtain ⟨a,ax⟩ := used
      have ma := (pair_domain mh ax).1
      have ex := map_at mh ax
      obtain ⟨z,mz,hit,pos⟩ := assigned _ ma
      rw [ex] at hit pos
      refine ⟨z,mz,?_,fun _ => (choice_atom_iff bi std ker mx mz).mpr pos⟩
      intro d dx
      have e := inj _ _ ma (pair_domain mh dx).1 (ex.trans (map_at mh dx).symm)
      exact e ▸ hit
    by_cases xr : V.mem x r
    · obtain ⟨z,mz⟩ := inhabited_of_ne (V := V) std.1
      exact ⟨z,mz,fun a h => (used ⟨a,h⟩).elim,fun m => (m xr).elim⟩
    have pr := ker.2.1 _ mx
    obtain ⟨z,mz,pos⟩ := atom_in_event bi std pr (outside _ mx xr) std.2.1.2.1 (probability_full pr)
    exact ⟨z,mz,fun a h => (used ⟨a,h⟩).elim,fun _ => (choice_atom_iff bi std ker mx mz).mpr pos⟩)
  refine ⟨_,mf,fun a ma => ⟨_,(mh.2 _ ma).1,(ev _ (mh.2 _ ma).1).1 a (mh.2 _ ma).2⟩,?_⟩
  exact fun x mx no => (choice_atom_iff bi std ker mx (mf.2 _ mx).1).mp ((ev _ mx).2 no)

theorem selected_off_null (bi : BorelI V.toSets i b) (std : Standard V.toSets i b y c)
    (pr : Probability V.toSets i b μ) (out : Product V.toSets i b y c w e)
    (ker : Kernel V.toSets i b y c Q) (mf : V.Map f i y)
    (mr : V.mem r b) (zr : V.app μ r = V.empty)
    (atom : ∀ x, V.mem x i → ¬ V.mem x r → V.app (V.app Q x) (V.singleton (V.app f x)) ≠ V.empty)
    (ma : V.mem a e) (null : AE V.toSets i b μ (VerticalNull V.toSets y Q a)) :
    AE V.toSets i b μ (fun x => ¬ V.atPair a x (V.app f x)) := by
  obtain ⟨s,ms,zs,off⟩ := null
  obtain ⟨u,un⟩ := union_set V r s
  obtain ⟨mu,zu⟩ := null_cup pr mr ms zr zs un
  obtain ⟨g,mg,sec⟩ := sections std.2.1 out ma
  refine ⟨_,mu,zu,?_⟩
  intro x mx miss hit
  apply atom _ mx (fun h => miss ((un _).mpr (.inl h)))
  obtain ⟨t,st,zero⟩ := off x mx (fun h => miss ((un _).mpr (.inr h)))
  have mt : V.mem t c := (section_eq (sec _ mx) st) ▸ (mg.2 _ mx).1
  have fx := (mf.2 _ mx).1
  have le := IU11122.measure_mono (ker.2.1 _ mx) (standard_singleton bi std fx) mt
    (fun z m => ((singleton_iff V.laws _ _).mp m).symm ▸ (st _).mpr ⟨fx,hit⟩)
  rw [zero] at le
  exact empty_bound le

end
end IU11121.Spectra.FreshRows
