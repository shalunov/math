import IU11121RowsGrowthRoom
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


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N

theorem map_graph_eq (mf : V.Map f i X) : V.Equinum i f := by
  obtain ⟨r,hr⟩ := V.relate i f (V.env f)
    (fun z => ∃ y, V.atPair (z 2) (z 0) y ∧ z 1 = V.ordered (z 0) y) (by sets16410)
  obtain ⟨g,mg,k⟩ := select hr (by
    intro x mx
    have h := (mf.2 _ mx).2
    exact ⟨_,h,_,h,rfl⟩)
  have code (x) (mx : V.mem x i) : V.app g x = V.ordered x (V.app f x) := by
    obtain ⟨y,m,e⟩ := k x mx
    rw [map_at mf (show V.atPair f x y from m)]
    exact e
  refine ⟨g,mg,?_,?_⟩
  · intro a b ma mb e
    rw [code _ ma,code _ mb] at e
    exact (ordered_inj (M:=V) e).1
  intro z mz
  obtain ⟨x,mx,rfl⟩ := mf.1 _ mz
  exact ⟨_,mx,code _ mx⟩

theorem size_of_map (mf : V.Map f i X) (fin : FiniteSet V i) :
    FiniteSet V f ∧ number V f = number V i := by
  have eq := map_graph_eq mf
  have ff := finite_of_bound (sym_bound eq) fin
  exact ⟨ff,((number_eq fin ff).mp eq).symm⟩

theorem reindex_words (sx : Space V i X) (sy : Space V j Y) (mf : V.Map f i j)
    (onto : V.Onto f i j) : V.AtMost Y X := by
  obtain ⟨r,hr⟩ := V.relate Y X (V.env f) (fun z =>
    ∀ a b d, V.atPair (z 2) a b → V.atPair (z 0) b d → V.atPair (z 1) a d) (by sets16410)
  apply disjoint_codes hr
  · intro y my
    have m := (sy _).mp my
    obtain ⟨g,mg,e⟩ := IU11122.compose_internal mf m
    refine ⟨g,(sx _).mpr mg,?_⟩
    intro a b d ab bd
    have ma := (pair_domain mf ab).1
    change V.atPair g a d
    have eq := e _ ma
    rw [map_at mf (show V.atPair f a b from ab),map_at m (show V.atPair y b d from bd)] at eq
    exact eq ▸ (mg.2 _ ma).2
  intro y z x my mz mx h l
  apply V.map_ext ((sy _).mp my) ((sy _).mp mz)
  intro b mb
  obtain ⟨a,ma,rfl⟩ := onto _ mb
  have p := (mf.2 _ ma).2
  have ex : V.atPair x a (V.app y (V.app f a)) := h _ _ _ p ((((sy _).mp my).2 _ mb).2)
  have ez : V.atPair x a (V.app z (V.app f a)) := l _ _ _ p ((((sy _).mp mz).2 _ mb).2)
  exact (map_at ((sx _).mp mx) ex).symm.trans (map_at ((sx _).mp mx) ez)

theorem word_count (fin : FiniteSet V i) (sx : Space V i X) :
    number V X = internalExp 2 (number V i) := by
  let n := number V i
  obtain ⟨Y,sy⟩ := V.map_space n.val V.two
  obtain ⟨f,mf,inj,onto⟩ : V.Equinum i n.val := (size_spec fin).2
  obtain ⟨g,mg,_,rev,_⟩ := inverse mf inj onto
  have eq := le_antisymm
    ((number_le (finite_space fin sx) (finite_space n.finite sy)).mp (reindex_words sy sx mg rev))
    ((number_le (finite_space n.finite sy) (finite_space fin sx)).mp (reindex_words sx sy mf onto))
  rw [eq]
  apply exp_count (α:=n)
  rw [model_two]
  exact sy

end
end IU11121.Spectra.FreshRows
