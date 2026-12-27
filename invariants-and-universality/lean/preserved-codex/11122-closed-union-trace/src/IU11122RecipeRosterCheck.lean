import IU11122RationalLayers

set_option maxHeartbeats 12000000
set_option maxRecDepth 4200
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
open IU11121.Forcing IU11121.Extension
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {S c K H R Q p L U M W A B F J t n m x : V.obj}

variable {ord : Forcing.Order V.toSets} (P : Presentation ord) {G : Set V.obj}
    (gen : Generic ord G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

/-- The extension has its own full recipe space. Only inclusion of the
checked old space into this target is asserted. Both levels of the
syntax retain the original internal order. -/
structure RecipeRosterCheck (K R Q : V.obj) (K' R' : (𝓔).obj) : Prop where
  catalog : ι K = K'
  space : RecipeSpace 𝓔 K' R'
  inclusion : (𝓔).sub (ι R) R'
  checked : (𝓔).Map (ι Q) (𝓔).omega R'
  row : ∀ n, V.mem n V.omega → (𝓔).app (ι Q) (ι n) = ι (V.app Q n)
  address : ∀ n m, V.mem n V.omega → V.mem m V.omega →
    (𝓔).app ((𝓔).app (ι Q) (ι n)) (ι m) = ι (V.app (V.app Q n) m)
  allRows : ∀ u, (𝓔).mem u (𝓔).omega → ∃ n, V.mem n V.omega ∧ ι n = u ∧
    (𝓔).app (ι Q) u = ι (V.app Q n) ∧ (𝓔).Map ((𝓔).app (ι Q) u) (𝓔).omega K' ∧
    ∀ v, (𝓔).mem v (𝓔).omega → ∃ m, V.mem m V.omega ∧ ι m = v ∧
      (𝓔).app ((𝓔).app (ι Q) u) v = ι (V.app (V.app Q n) m)

theorem check_recipe_roster {K' : (𝓔).obj}
    (cat : OpenCatalog V K) (cat' : OpenCatalog 𝓔 K')
    (sp : RecipeSpace V K R) (mq : V.Map Q V.omega R) :
    ∃ R', RecipeRosterCheck P gen K R Q K' R' := by
  obtain ⟨R',sp'⟩ := recipe_space 𝓔 K'
  have inc : (𝓔).sub (ι R) R' := by
    intro a ma
    obtain ⟨p,mp,rfl⟩ := (old_members P gen R _).mp ma
    exact (sp' _).mpr (check_open_recipe P gen cat cat' ((sp _).mp mp)).1
  have mc : (𝓔).Map (ι Q) (𝓔).omega (ι R) := check_map P gen mq
  have map : (𝓔).Map (ι Q) (𝓔).omega R' :=
    ⟨mc.1,fun u mu => ⟨inc _ (mc.2 u mu).1,(mc.2 u mu).2⟩⟩
  have atRow (n) (mn : V.mem n V.omega) :
      (𝓔).app (ι Q) (ι n) = ι (V.app Q n) := check_app P gen mq mn
  refine ⟨R',open_catalog_eq P gen cat cat',sp',inc,map,atRow,?_,?_⟩
  · intro n m mn mm
    rw [atRow n mn]
    exact (check_open_recipe P gen cat cat' ((sp _).mp (mq.2 n mn).1)).2.1 m mm
  intro u mu
  obtain ⟨n,mn,rfl⟩ := (old_members P gen V.omega _).mp mu
  obtain ⟨typed,_,all⟩ := check_open_recipe P gen cat cat' ((sp _).mp (mq.2 n mn).1)
  refine ⟨n,mn,rfl,atRow n mn,?_⟩
  rw [atRow n mn]
  exact ⟨typed,all⟩

/-- Identify both selected event values with those of the original
single-recipe trace. This changes neither of the selected graphs. -/
theorem aligned_recipe_trace {S' c' K' H' R' t' A' B' F' J' : (𝓔).obj}
    (hs : ∀ x, V.mem x S ↔ SignedCut V x) (rc : Rays V S c)
    (hs' : ∀ y, (𝓔).mem y S' ↔ SignedCut 𝓔 y) (rc' : Rays 𝓔 S' c')
    (book : OpenBook V S c K H) (book' : OpenBook 𝓔 S' c' K' H')
    (gr : RationalLayers V S c K H R Q t A B F J)
    (fr : RationalLayers 𝓔 S' c' K' H' R' (ι Q) t' A' B' F' J')
    (mn : V.mem n V.omega) :
    ∃ L L', OpenRecipeTrace P gen S c K H (V.app Q n) L (V.app A n)
      S' c' K' H' L' ((𝓔).app A' (ι n)) := by
  have mp := (gr.evaluator.space _).mp (gr.input.2 n mn).1
  obtain ⟨L,U,L',U',tr⟩ := supplied_open_book_trace P gen hs rc hs' rc' book book' mp
  obtain ⟨_,run⟩ := gr.runs n mn
  have mn' : (𝓔).mem (ι n) (𝓔).omega := (old_iff P gen n V.omega).mpr mn
  obtain ⟨_,run'⟩ := fr.runs (ι n) mn'
  rw [check_app P gen gr.input mn] at run'
  have eq := (recipe_result_unique tr.ground.events tr.ground.union run.events run.union).2
  have eq' := (recipe_result_unique tr.fresh.events tr.fresh.union run'.events run'.union).2
  subst U
  subst U'
  exact ⟨L,L',tr⟩

end
end IU11122
