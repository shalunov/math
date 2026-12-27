import IU11122OpenSections

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ η ζ ξ κ π₀ : V.obj}

/-- Flatten a family of recipes internally, retaining both indices. -/
theorem recipe_entries {R : V.obj} (sp : RecipeSpace V K R) (mp : V.Map A V.omega R)
    (jj : V.Product V.omega V.omega J) :
    ∃ W, V.Map W J K ∧ ∀ n, V.mem n V.omega → ∀ m, V.mem m V.omega →
      V.app W (V.ordered n m) = V.app (V.app A n) m := by
  obtain ⟨D,rel⟩ := V.relate J K (V.env A)
    (fun s => ∃ n m a, s 0 = V.ordered n m ∧ V.atPair (s 2) n a ∧ V.atPair a m (s 1))
    (by int16410)
  obtain ⟨W,mW,rule⟩ := select rel (by
    intro t mt
    obtain ⟨n,m,mn,mm,rfl⟩ := (jj _).mp mt
    have row := ((sp _).mp (mp.2 _ mn).1).2 _ mm
    exact ⟨_,row.1,n,m,_,rfl,(mp.2 _ mn).2,row.2⟩)
  refine ⟨W,mW,?_⟩
  intro n mn m mm
  obtain ⟨n',m',a,eq,edge,edge'⟩ := rule _ ((jj _).mpr ⟨_,_,mn,mm,rfl⟩)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
  change V.atPair A n a at edge
  rw [← map_at mp edge] at edge'
  exact (map_at ((sp _).mp (mp.2 _ mn).1) edge').symm

variable (fair : FairProduct V.toSets k j x b μ)
    (P : Presentation (randomOrder V.laws fair.2.2.2.1)) {G : Set V.obj}
    (gen : Generic (randomOrder V.laws fair.2.2.2.1) G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

include fair gen in
theorem active_truth (mf : V.Map f V.omega b) (tb : SectionTable V S b q H f X U)
    (mn : V.mem n V.omega) (mz : V.mem z S) :
    V.app U (V.ordered n z) ∈ G ↔
      ∃ i, V.mem i V.omega ∧ ActiveTag V q H n z i ∧ V.app f i ∈ G := by
  have alg : Algebra V j x b := ⟨fair.2.1,fair.2.2.1⟩
  obtain ⟨w,mw,rule⟩ := active_roster alg mf q H n z
  have un := (active_union mf mw rule).mpr (tb.2.2 _ mn _ mz)
  refine (union_truth alg fair.2.2.2.1 mw un gen).trans ?_
  constructor
  · rintro ⟨i,mi,g⟩
    by_cases h : ActiveTag V q H n z i
    · rw [(rule i mi).1 h] at g
      exact ⟨i,mi,h,g⟩
    rw [(rule i mi).2 h] at g
    have v : Positive V.toSets b μ V.empty := gen.valid _ g
    exact (v.2 fair.2.2.2.1.2.2.2.1).elim
  rintro ⟨i,mi,act,g⟩
  exact ⟨i,mi,by rwa [(rule i mi).1 act]⟩

theorem query_truth (rq : RecipeQueries V K J T q)
    (bank : Bank fair P p τ q f) (gp : p ∈ G) (mi : V.mem i V.omega)
    (entry : QueryAt V q i n m a) :
    V.app f i ∈ G ↔ (𝓔).atPair (gen.name τ) ((𝓔).ordered (ι n) (ι m)) (ι a) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,read⟩ := bank.2.2
  have truth := (read gen gp).2.2.2.2.2.2.2.2.1 i mi
  refine truth.1.trans ?_
  have eq : V.app q i = V.ordered (V.ordered n m) a := map_at rq.2.2.1 entry
  have eq₁ : ι (V.ordered n m) = (𝓔).ordered (ι n) (ι m) := old_ordered P gen n m
  have eq₂ : ι (V.ordered (V.ordered n m) a) =
      (𝓔).ordered (ι (V.ordered n m)) (ι a) := old_ordered P gen _ _
  rw [eq,eq₂,eq₁]
  rfl

theorem section_truth {S' c' K' H' W' L' U' : (𝓔).obj}
    (hs : ∀ y, V.mem y S ↔ SignedCut V y) (book : OpenBook V S c K H)
    (rq : RecipeQueries V K J T q) (bank : Bank fair P p τ q f)
    (tb : SectionTable V S b q H f X U) (gp : p ∈ G)
    (hs' : ∀ y, (𝓔).mem y S' ↔ SignedCut 𝓔 y) (fresh : OpenBook 𝓔 S' c' K' H')
    (mw : (𝓔).Map (gen.name τ) (ι J) K')
    (mn : V.mem n V.omega) (run : OpenRecipeRun 𝓔 S' c' K' H' W' L' U')
    (row : ∀ m, V.mem m V.omega →
      (𝓔).app (gen.name τ) ((𝓔).ordered (ι n) (ι m)) = (𝓔).app W' (ι m))
    (mz : V.mem z S) :
    V.app U (V.ordered n z) ∈ G ↔ (𝓔).mem (ι z) U' := by
  refine (active_truth fair gen bank.1 tb mn mz).trans (Iff.trans ?_ (run.union _).symm)
  constructor
  · rintro ⟨i,mi,⟨m,a,h,ent,edge,hit⟩,ig⟩
    obtain ⟨n',m',a',_,mm,ma,ent'⟩ := rq.entry mi
    obtain ⟨rfl,rfl,rfl⟩ := rq.unique ent ent'
    have v := (query_truth fair P gen rq bank gp mi ent).mp ig
    have mm' : (𝓔).mem (ι m) (𝓔).omega := (old_iff P gen _ _).mpr mm
    refine ⟨ι m,mm',?_⟩
    rw [run.events.2.2 _ mm',← row _ mm,map_at mw v]
    exact (open_book_tag_trace P gen hs hs' book fresh ma mz).mpr
      (by rw [map_at book.2.1 edge]; exact hit)
  rintro ⟨m',mm',hit⟩
  obtain ⟨m,mm,rfl⟩ := (old_members P gen V.omega m').mp mm'
  have ma := (run.events.1.2 _ mm').1
  rw [← open_catalog_eq P gen book.1 fresh.1] at ma
  obtain ⟨a,ma,eq⟩ := (old_members P gen K _).mp ma
  obtain ⟨i,mi,entry⟩ := rq.hits mn mm ma
  rw [run.events.2.2 _ mm',← eq] at hit
  refine ⟨i,mi,⟨m,a,_,entry,(book.2.1.2 _ ma).2,
    (open_book_tag_trace P gen hs hs' book fresh ma mz).mp hit⟩,
    (query_truth fair P gen rq bank gp mi entry).mpr ?_⟩
  have mem : (𝓔).mem ((𝓔).ordered (ι n) (ι m)) (ι J) :=
    (product_entry (check_product P gen rq.1) _ _).mpr
      ⟨(old_iff P gen _ _).mpr mn,(old_iff P gen _ _).mpr mm⟩
  rw [eq,← row _ mm]
  exact (mw.2 _ mem).2

end
end IU11122
