import IU11121RowsMaxZone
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


theorem essential_region (pr : Probability V.toSets i b μ) (mr : V.mem r b) (E : V.obj) :
    ∃ s, V.mem s b ∧ V.sub s r ∧ (∀ x, V.mem x r → V.mem x E → V.mem x s) ∧
      ∀ t, V.mem t b → V.sub t s → Disjoint V.toSets t E → V.app μ t = V.empty := by
  obtain ⟨D,hd⟩ := V.cut b (push r (V.env E)) (fun s =>
    V.sub (s 0) (s 1) ∧ Disjoint V.toSets (s 0) (s 2)) (by unfold Disjoint;sets16410)
  change ∀ t, V.mem t D ↔ V.mem t b ∧ V.sub t r ∧ Disjoint V.toSets t E at hd
  have sub : V.sub D b := fun _ m => ((hd _).mp m).1
  have cl : UnionClosed V b D := by
    refine ⟨sub,(hd _).mpr ⟨sigma_empty pr.1,fun _ m => (V.laws.empty_spec _ m).elim,
      fun _ m => (V.laws.empty_spec _ m).elim⟩,?_⟩
    intro g t mg un
    refine (hd _).mpr ⟨pr.1.2.2.2 _ _ (codomain mg sub) un,?_,?_⟩
    · intro x m
      obtain ⟨n,mn,hit⟩ := (un _).mp m
      exact ((hd _).mp (mg.2 _ mn).1).2.1 _ hit
    intro x m
    obtain ⟨n,mn,k⟩ := (un _).mp m
    exact ((hd _).mp (mg.2 _ mn).1).2.2 _ k
  obtain ⟨t,mt,top⟩ := maximal_event pr cl
  have bound : V.sub (omitE V r t) r := fun _ m => ((onO _ _ _ _).mp m).1
  refine ⟨_,inO (sigma_field pr.1) mr (sub _ mt),bound,?_,?_⟩
  · exact fun x mx me => (onO _ _ _ _).mpr ⟨mx,fun h => ((hd _).mp mt).2.2 x h me⟩
  exact fun z mz zs dis => maximal_off pr cl mt top
    ((hd _).mpr ⟨mz,join_sub zs bound,dis⟩) fun _ m => ((onO _ _ _ _).mp (zs _ m)).2

def NullTraces (V : ZFCModel.{0}) (i b μ y c A : V.obj) :=
  ∀ g, Meas V.toSets i b y c g →
    AE V.toSets i b μ (fun x => ¬ V.atPair A x (V.app g x))

/-- The partial-graph case of the book's graph-null assertion. -/
def PartialGN (V : ZFCModel.{0}) (i b μ y c p d : V.obj) :=
  ∀ A, V.sub A p → (∀ x v w, V.atPair A x v → V.atPair A x w → v = w) →
    NullTraces V i b μ y c A → ∀ ν, Probability V.toSets p d ν →
      FirstMarginal V.toSets b y μ ν → ∃ t, V.mem t d ∧ V.app ν t = V.empty ∧ V.sub A t

theorem residual_traces (pr : Probability V.toSets i b μ) (prod : Product V.toSets i b y c p d)
    (mf : V.Map f i y) (ma : V.mem a d) (mr : V.mem r b)
    (maxr : ∀ s g, V.mem s b → Part V i b μ y c f g s → OnEvent V a s g →
        Disjoint V.toSets s r → V.app μ s = V.empty)
    (sub : ∀ x z, V.atPair A x z → V.atPair a x z ∧ ¬ V.mem x r ∧ V.atPair f x z) :
    NullTraces V i b μ y c A := by
  intro g mg
  obtain ⟨e,me,rd⟩ := selector_event pr.1 prod mg ma
  obtain ⟨E,hE⟩ := equality_set mf mg.1
  obtain ⟨s,ms,se,cover,thick⟩ :=
    essential_region pr (inO (sigma_field pr.1) me mr) E
  have adh : Part V i b μ y c f g s := by
    refine ⟨mg,fun t mt ts diff => thick t mt ts ?_⟩
    exact fun x m h => diff _ m (((hE _).mp h).2.symm)
  have zero := maxr s g ms adh
    (fun _ m => ((rd _).mp ((onO _ _ _ _).mp (se _ m)).1).2)
    (fun _ m => ((onO _ _ _ _).mp (se _ m)).2)
  refine ⟨s,ms,zero,?_⟩
  intro x mx miss m
  obtain ⟨hit,no,fx⟩ := sub _ _ m
  exact miss (cover _ ((onO _ _ _ _).mpr ⟨(rd _).mpr ⟨mx,hit⟩,no⟩)
    ((hE _).mpr ⟨mx,map_at mf fx⟩))

end
end IU11121.Spectra.FreshRows
