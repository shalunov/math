import IU11122RecipeRosterCheck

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

/-- Old-point membership for both event graphs and for the resulting
F-sigma union and G-delta intersection, with the full two evaluations. -/
structure RationalLayerTrace (S c K H R Q t A B F J : V.obj)
    (S' c' K' H' R' t' A' B' F' J' : (𝓔).obj) : Prop where
  book : OpenBook 𝓔 S' c' K' H'
  codes : RecipeRosterCheck P gen K R Q K' R'
  ground : RationalLayers V S c K H R Q t A B F J
  fresh : RationalLayers 𝓔 S' c' K' H' R' (ι Q) t' A' B' F' J'
  aligned : ∀ n, V.mem n V.omega → ∃ L L',
    OpenRecipeTrace P gen S c K H (V.app Q n) L (V.app A n)
      S' c' K' H' L' ((𝓔).app A' (ι n))
  openTrace : ∀ n, V.mem n V.omega → ∀ x, V.mem x S →
    ((𝓔).mem (ι x) ((𝓔).app A' (ι n)) ↔ V.mem x (V.app A n))
  closedTrace : ∀ n, V.mem n V.omega → ∀ x, V.mem x S →
    ((𝓔).mem (ι x) ((𝓔).app B' (ι n)) ↔ V.mem x (V.app B n))
  fTrace : ∀ x, V.mem x S → ((𝓔).mem (ι x) F' ↔ V.mem x F)
  gTrace : ∀ x, V.mem x S → ((𝓔).mem (ι x) J' ↔ V.mem x J)

/-- The event at a given position is compared at old points through
the single-recipe theorem. For the union, recover the old index of an
arbitrary extension witness before applying the position comparison. -/
theorem rational_layer_trace_with_books {S' c' K' H' : (𝓔).obj}
    (hs : ∀ x, V.mem x S ↔ SignedCut V x) (rc : Rays V S c)
    (hs' : ∀ y, (𝓔).mem y S' ↔ SignedCut 𝓔 y) (rc' : Rays 𝓔 S' c')
    (book : OpenBook V S c K H) (book' : OpenBook 𝓔 S' c' K' H')
    (sp : RecipeSpace V K R) (mq : V.Map Q V.omega R) :
    ∃ R' t A B F J t' A' B' F' J',
      RationalLayerTrace P gen S c K H R Q t A B F J S' c' K' H' R' t' A' B' F' J' := by
  obtain ⟨R',codes⟩ := check_recipe_roster P gen book.1 book'.1 sp mq
  obtain ⟨t,A,B,F,J,gr⟩ := rational_layers rc book sp mq
  obtain ⟨t',A',B',F',J',fr⟩ := rational_layers rc' book' codes.space codes.checked
  have aligned (n) (mn : V.mem n V.omega) :=
    aligned_recipe_trace P gen hs rc hs' rc' book book' gr fr mn
  have point (x) (mx : V.mem x S) : (𝓔).mem (ι x) S' :=
    (hs' _).mpr (signedCut_check P gen ((hs _).mp mx))
  have op (n) (mn : V.mem n V.omega) (x) (mx : V.mem x S) :
      (𝓔).mem (ι x) ((𝓔).app A' (ι n)) ↔ V.mem x (V.app A n) := by
    obtain ⟨_,_,tr⟩ := aligned n mn
    exact tr.trace _ mx
  have cl (n) (mn : V.mem n V.omega) (x) (mx : V.mem x S) :
      (𝓔).mem (ι x) ((𝓔).app B' (ι n)) ↔ V.mem x (V.app B n) := by
    have mn' : (𝓔).mem (ι n) (𝓔).omega := (old_iff P gen n V.omega).mpr mn
    exact (fr.relative (ι n) mn' (ι x)).trans
      ((and_congr (iff_of_true (point x mx) mx) (not_congr (op n mn x mx))).trans
        (gr.relative n mn x).symm)
  have ft (x) (mx : V.mem x S) : (𝓔).mem (ι x) F' ↔ V.mem x F := by
    refine (fr.fUnion (ι x)).trans (Iff.trans ?_ (gr.fUnion x).symm)
    constructor
    · rintro ⟨u,mu,hit⟩
      obtain ⟨n,mn,rfl,_⟩ := codes.allRows _ mu
      exact ⟨n,mn,(cl n mn x mx).mp hit⟩
    rintro ⟨n,mn,hit⟩
    exact ⟨ι n,(old_iff P gen n V.omega).mpr mn,(cl n mn x mx).mpr hit⟩
  refine ⟨R',t,A,B,F,J,t',A',B',F',J',book',codes,gr,fr,aligned,op,cl,ft,?_⟩
  intro x mx
  exact (fr.gDiff (ι x)).trans
    ((and_congr (iff_of_true (point x mx) mx) (not_congr (ft x mx))).trans
      (gr.gDiff x).symm)

/-- A fresh decoder over S' is made once for all the checked rows. -/
theorem rational_layer_trace {S' c' : (𝓔).obj}
    (hs : ∀ x, V.mem x S ↔ SignedCut V x) (rc : Rays V S c)
    (hs' : ∀ y, (𝓔).mem y S' ↔ SignedCut 𝓔 y) (rc' : Rays 𝓔 S' c')
    (book : OpenBook V S c K H) (sp : RecipeSpace V K R) (mq : V.Map Q V.omega R) :
    ∃ K' H' R' t A B F J t' A' B' F' J',
      RationalLayerTrace P gen S c K H R Q t A B F J S' c' K' H' R' t' A' B' F' J' := by
  obtain ⟨K',H',fresh⟩ := open_book rc'
  exact ⟨K',H',rational_layer_trace_with_books P gen hs rc hs' rc' book fresh sp mq⟩

end
end IU11122
