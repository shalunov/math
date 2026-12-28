import IU11121RowsNullTraces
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


def Available (V : ZFCModel.{0}) (i b μ y c d f ν : V.obj) :=
  ∀ a, V.mem a d → ∃ r h, V.mem r b ∧ Part V i b μ y c f h r ∧ OnEvent V a r h ∧
    ∀ t, V.mem t d → V.sub t a → (∀ x z, V.atPair t x z → ¬ V.mem x r) →
      V.app ν t = V.empty

theorem available_from_null (pr : Probability V.toSets i b μ) (prod : Product V.toSets i b y c p d)
    (gn : PartialGN V i b μ y c p d) (mf : V.Map f i y)
    (graph : Graph V.toSets i b y p d μ f ν) : Available V i b μ y c d f ν := by
  intro a ma
  obtain ⟨r,h,mr,ph,inside,maxr⟩ := maximal_zone pr mf a c
  obtain ⟨A,hA⟩ := V.cut a (push r (V.env f))
    (fun s => ∃ x z, s 0 = V.ordered x z ∧ ¬ V.mem x (s 1) ∧ V.atPair (s 2) x z)
    (by sets16410)
  have ap := event_subset graph.1.1 ma
  have sub : V.sub A p := fun _ m => ap _ ((hA _).mp m).1
  have read (x z) : V.atPair A x z ↔ V.atPair a x z ∧ ¬ V.mem x r ∧ V.atPair f x z := by
    constructor
    · intro m
      obtain ⟨u,j,v,e,no,ev⟩ := (hA _).mp m
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
      exact ⟨u,no,ev⟩
    exact fun m => (hA _).mpr ⟨m.1,x,z,rfl,m.2⟩
  have funA : ∀ x v w, V.atPair A x v → V.atPair A x w → v = w :=
    fun _ _ _ v w => (map_at mf ((read _ _).mp v).2.2).symm.trans
      (map_at mf ((read _ _).mp w).2.2)
  have null := residual_traces pr prod mf ma mr maxr (fun _ _ => (read _ _).mp)
  obtain ⟨u,mu,zero,cover⟩ := gn _ sub funA null ν graph.1 graph.2.1
  refine ⟨_,_,mr,ph,inside,?_⟩
  intro t mt ta off
  apply split_null V.laws graph.1 mt mu zero
  intro v mv diff
  apply graph.2.2 _ mv
  rintro ⟨x,mx,m⟩
  obtain ⟨tx,miss⟩ := (diff _).mp m
  exact miss (cover _ ((read _ _).mpr ⟨ta _ tx,off _ _ tx,(mf.2 _ mx).2⟩))

end
end IU11121.Spectra.FreshRows
