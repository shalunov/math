import IU11121RowsGenerators
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem graph_relation (prod : Product V.toSets i b y c p d) (mf : V.Map f i y)
    (law : Graph V.toSets i b y p d μ f ν) :
    ∃ L, FullRelation V L i p d ν ∧
      ∀ x z, V.atPair L x z ↔ V.mem x i ∧ z = V.ordered x (V.app f x) := by
  obtain ⟨L,point⟩ := graph_point prod.1 mf
  have read (x z) : V.atPair L x z ↔ V.mem x i ∧ z = V.ordered x (V.app f x) := by
    constructor
    · intro m
      have mx := (pair_domain point.1 m).1
      exact ⟨mx,(map_at point.1 m).symm.trans (point.2 _ mx)⟩
    rintro ⟨mx,rfl⟩
    rw [← point.2 _ mx]
    exact (point.1.2 _ mx).2
  exact ⟨L,⟨fun _ _ m => pair_domain point.1 m,
    fun e me no => law.2.2 e me fun ⟨x,mx,hit⟩ => no _ _ ((read _ _).mpr ⟨mx,rfl⟩) hit⟩,read⟩

theorem extension_by_graph (lb : Leb V.toSets i b μ) (prod : Product V.toSets i b i b p d)
    (all : ∀ f, V.Map f i i → ∃ ν, Graph V.toSets i b i p d μ f ν) :
    AllExtensions V.toSets i b μ := by
  rintro e ⟨f,mf,gen⟩
  obtain ⟨g,mg,ev⟩ := generator_map lb.1 mf
  obtain ⟨ν,law⟩ := all _ mg
  obtain ⟨L,full,read⟩ := graph_relation prod mg law
  have sig := lb.2.1.1
  have base (a t) (_ma : V.mem a b) (box : ProdSet V.toSets a i t) : Shadow V L a t := by
    intro x y xy
    obtain ⟨mx,rfl⟩ := (read _ _).mp xy
    exact (and_iff_left (mg.2 _ mx).1).symm.trans (prod_mem box).symm
  obtain ⟨h,mh,lifted⟩ := shadow_generated gen prod.2.1 full (by
    intro a m
    rcases m with ma|⟨n,mn,rfl⟩
    · obtain ⟨t,ct⟩ := V.cartesian a i
      exact ⟨_,prod.2.2.1 _ ⟨_,_,ma,sig.2.1,ct⟩,base _ _ ma ct⟩
    obtain ⟨v,mv,pre⟩ := ev _ mn
    obtain ⟨t,ct⟩ := V.cartesian i v
    refine ⟨_,prod.2.2.1 _ ⟨_,_,sig.2.1,mv,ct⟩,?_⟩
    intro x y xy
    obtain ⟨_,rfl⟩ := (read _ _).mp xy
    exact (pre x).trans (prod_mem ct).symm)
  obtain ⟨ρ,pρ,eq⟩ := shadow_probability gen.1 law.1 full mh lifted
  refine ⟨ρ,pρ,?_⟩
  intro a ma
  obtain ⟨t,ct,ht⟩ := law.2.1 _ ma
  exact (eq _ _ (gen.2.1 _ (.inl ma)) (prod.2.2.1 _ ⟨_,_,ma,sig.2.1,ct⟩) (base _ _ ma ct)).trans ht

theorem extensions_from_extremes (lb : Leb V.toSets i b μ)
    (ex : ForGraphs V.toSets i b μ (HasExtreme V.toSets)) :
    AllExtensions V.toSets i b μ := by
  obtain ⟨_,_,prod⟩ := plane_events lb.2.1.1
  apply extension_by_graph lb prod
  intro f mf
  obtain ⟨ν,h,_⟩ := ex _ _ _ _ _ (interval_standard lb) prod mf
  exact ⟨ν,h⟩

end
end IU11121.Spectra.FreshRows
