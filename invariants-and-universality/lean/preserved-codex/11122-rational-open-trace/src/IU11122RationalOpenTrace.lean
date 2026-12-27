import IU11122OpenRecipeRun

set_option maxHeartbeats 12000000
set_option maxRecDepth 4200
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
open IU11121.Forcing IU11121.Extension
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {x y c S i K H l r p n e L U : V.obj}

variable {R : Forcing.Order V.toSets} (P : Presentation R) {G : Set V.obj}
    (gen : Generic R G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

/-- Only K and p cross as checked syntax. Each decoder, event graph
and union is evaluated on its own full carrier. -/
structure OpenRecipeTrace (S c K H p L U : V.obj) (S' c' K' H' L' U' : (𝓔).obj) : Prop where
  book : OpenBook 𝓔 S' c' K' H'
  catalog : ι K = K'
  syntaxMap : (𝓔).Map (ι p) (𝓔).omega K'
  atOld : ∀ n, V.mem n V.omega → (𝓔).app (ι p) (ι n) = ι (V.app p n)
  allIndices : ∀ m, (𝓔).mem m (𝓔).omega →
    ∃ n, V.mem n V.omega ∧ ι n = m ∧ (𝓔).app (ι p) m = ι (V.app p n)
  tag : ∀ i, V.mem i K → ∀ x, V.mem x S →
    ((𝓔).mem (ι x) ((𝓔).app H' (ι i)) ↔ V.mem x (V.app H i))
  ground : OpenRecipeRun V S c K H p L U
  fresh : OpenRecipeRun 𝓔 S' c' K' H' (ι p) L' U'
  position : ∀ n, V.mem n V.omega → ∀ x, V.mem x S →
    ((𝓔).mem (ι x) ((𝓔).app L' (ι n)) ↔ V.mem x (V.app L n))
  trace : ∀ x, V.mem x S → ((𝓔).mem (ι x) U' ↔ V.mem x U)
  padding : (∀ n, V.mem n V.omega → V.app p n = openPad V) →
    U = V.empty ∧ U' = (𝓔).empty ∧
    ∀ m, (𝓔).mem m (𝓔).omega →
      (𝓔).app (ι p) m = openPad 𝓔 ∧ (𝓔).app L' m = (𝓔).empty

/-- The comparison also holds for any two supplied genuine books. -/
theorem supplied_open_book_trace {S' c' K' H' : (𝓔).obj}
    (hs : ∀ x, V.mem x S ↔ SignedCut V x) (rc : Rays V S c)
    (hs' : ∀ y, (𝓔).mem y S' ↔ SignedCut 𝓔 y) (rc' : Rays 𝓔 S' c')
    (book : OpenBook V S c K H) (fresh : OpenBook 𝓔 S' c' K' H')
    (mp : V.Map p V.omega K) :
    ∃ L U L' U', OpenRecipeTrace P gen S c K H p L U S' c' K' H' L' U' := by
  obtain ⟨mc,atOld,indices⟩ := check_open_recipe P gen book.1 fresh.1 mp
  obtain ⟨L,U,gr⟩ := interpret_open_recipe rc book mp
  obtain ⟨L',U',fr⟩ := interpret_open_recipe rc' fresh mc
  refine ⟨L,U,L',U',fresh,open_catalog_eq P gen book.1 fresh.1,mc,atOld,indices,
    fun _ mi _ mx => open_book_tag_trace P gen hs hs' book fresh mi mx,
    gr,fr,fun _ mn _ mx => open_position_trace P gen hs hs' book gr fr mn mx,
    fun _ mx => open_union_trace P gen hs hs' book gr fr mx,?_⟩
  intro pad
  have pad' (m) (mm : (𝓔).mem m (𝓔).omega) : (𝓔).app (ι p) m = openPad 𝓔 := by
    obtain ⟨n,mn,_,eq⟩ := indices m mm
    exact eq.trans ((congrArg ι (pad n mn)).trans (check_open_pad P gen))
  obtain ⟨nil,empty⟩ := fr.padded pad'
  exact ⟨(gr.padded pad).2,empty,fun m mm => ⟨pad' m mm,nil m mm⟩⟩

/-- Build a fresh book inside the very extension of P by gen and use
it on the checked recipe throughout the extension's signed space. -/
theorem rational_open_trace {S' c' : (𝓔).obj}
    (hs : ∀ x, V.mem x S ↔ SignedCut V x) (rc : Rays V S c)
    (hs' : ∀ y, (𝓔).mem y S' ↔ SignedCut 𝓔 y) (rc' : Rays 𝓔 S' c')
    (book : OpenBook V S c K H) (mp : V.Map p V.omega K) :
    ∃ K' H' L U L' U', OpenRecipeTrace P gen S c K H p L U S' c' K' H' L' U' := by
  obtain ⟨K',H',fresh⟩ := open_book rc'
  exact ⟨K',H',supplied_open_book_trace P gen hs rc hs' rc' book fresh mp⟩

end
end IU11122
