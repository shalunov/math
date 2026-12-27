import IU11122RetainedBitBorel

set_option maxHeartbeats 12000000
set_option maxRecDepth 3800
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
open IU11121.Forcing IU11121.Extension
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {k j x b μ S β γ z C I C₀ f h bits T t m r i : V.obj}

variable (fair : FairProduct V.toSets k j x b μ)
    (P : Presentation (randomOrder V.laws fair.2.2.2.1)) {G : Set V.obj}
    (gen : Generic (randomOrder V.laws fair.2.2.2.1) G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen


/-- The old label z(i) reads the very bit at (i,m). The last clause
identifies the old coordinate cylinder in the original filter. -/
structure NamedSymbolStrings (z I C₀ h : V.obj) (S' β' γ' array out : (𝓔).obj) : Prop where
  target : Rays 𝓔 ((𝓔).power (𝓔).omega) γ'
  labels : (𝓔).sub (ι C₀) S'
  lookup : RetainedBitMap 𝓔 S' β' γ' (ι C₀) (ι h) (ι I) (ι j) array out
  old : ∀ i, V.mem i I →
    (𝓔).mem (ι (V.app z i)) S' ∧ (𝓔).mem (ι (V.app z i)) (ι C₀) ∧
    (𝓔).app (ι h) (ι (V.app z i)) = ι i ∧
    ∀ m, (𝓔).mem m ((𝓔).app out (ι (V.app z i))) ↔
      (𝓔).mem m (𝓔).omega ∧ (𝓔).app array ((𝓔).ordered (ι i) m) = (𝓔).one
  cylinder : ∀ i, V.mem i I → ∀ m, V.mem m V.omega →
    ((𝓔).mem (ι m) ((𝓔).app out (ι (V.app z i))) ↔
      ∃ a ∈ G, BitEvent V.toSets x (V.ordered i m) V.one a)
  empty : C₀ = V.empty → ∀ t, (𝓔).mem t S' → (𝓔).app out t = (𝓔).empty

/-- Work with any given membership-generated target sigma algebra.
Only the old index bound and maps are checked into the extension.
The graph, its bit events and their measurability are built there. -/
theorem named_symbol_strings {S' β' γ' array : (𝓔).obj} (sym : Symbols V k S z)
    (res : IndexRestriction V k z C I C₀ f h) (nb : NamedBits fair P gen array)
    (hs : ∀ t, (𝓔).mem t S' ↔ SignedCut 𝓔 t) (rb : Rays 𝓔 S' β')
    (rg : Rays 𝓔 ((𝓔).power (𝓔).omega) γ') :
    ∃ out, NamedSymbolStrings fair P gen z I C₀ h S' β' γ' array out := by
  obtain ⟨_,small,mf,mh,_,ef,_,back⟩ := checked_index_data P gen res
  have incl : (𝓔).sub (ι I) (ι k) := by
    intro u mu
    obtain ⟨i,mi,rfl⟩ := (old_members P gen I _).mp mu
    exact (old_iff P gen _ _).mpr ((res.values i).mp mi).1
  have cs : (𝓔).sub (ι C₀) S' := by
    intro t mt
    obtain ⟨y,my,rfl⟩ := (old_members P gen C₀ _).mp mt
    obtain ⟨_,i,mi,edge⟩ := (res.codes y).mp my
    rw [← map_at sym.2.1 edge]
    exact (hs _).mpr (signedCut_check P gen ((sym.1 _).mp (sym.2.1.2 _ mi).1))
  have prod : ProdSet (𝓔).toSets (ι k) (𝓔).omega (ι j) := check_product P gen fair.1
  obtain ⟨out,lookup⟩ := retained_bit_map hs rb rg cs small prod incl mh nb.1.1
  have code (i) (mi : V.mem i I) : (𝓔).mem (ι (V.app z i)) (ι C₀) := by
    rw [← ef i mi]
    exact (mf.2 (ι i) ((old_iff P gen i I).mpr mi)).1
  have read (i) (mi : V.mem i I) (m) :
      (𝓔).mem m ((𝓔).app out (ι (V.app z i))) ↔
        (𝓔).mem m (𝓔).omega ∧ (𝓔).app array ((𝓔).ordered (ι i) m) = (𝓔).one := by
    rw [lookup.read _ (cs _ (code i mi)),back i mi,and_iff_right (code i mi)]
  refine ⟨out,rg,cs,lookup,fun i mi =>
    ⟨cs _ (code i mi),code i mi,back i mi,read i mi⟩,?_,?_⟩
  · intro i mi m mm
    have coord : V.mem (V.ordered i m) j :=
      (fair.1 _).mpr ⟨i,m,((res.values i).mp mi).1,mm,rfl⟩
    have mm' : (𝓔).mem (ι m) (𝓔).omega := (old_iff P gen _ _).mpr mm
    have pair : ι (V.ordered i m) = (𝓔).ordered (ι i) (ι m) := old_ordered P gen _ _
    have one : ι V.one = (𝓔).one := old_succ P gen V.empty
    refine (read i mi (ι m)).trans ((and_iff_right mm').trans ?_)
    rw [← pair,← one]
    exact nb.2 _ _ coord ((two_iff V.laws _).mpr (.inr rfl))
  intro eq
  apply lookup.vacant
  rw [eq]
  rfl

/-- Generate the membership cylinders on the actual power set of the
extension's omega and return the total Borel lookup. -/
theorem retained_symbol_lookup {S' β' array : (𝓔).obj} (sym : Symbols V k S z)
    (res : IndexRestriction V k z C I C₀ f h) (nb : NamedBits fair P gen array)
    (hs : ∀ t, (𝓔).mem t S' ↔ SignedCut 𝓔 t) (rb : Rays 𝓔 S' β') :
    ∃ γ' out, NamedSymbolStrings fair P gen z I C₀ h S' β' γ' array out := by
  obtain ⟨γ',rg⟩ := signed_borel 𝓔 ((𝓔).power (𝓔).omega)
  exact ⟨γ',named_symbol_strings fair P gen sym res nb hs rb rg⟩

end
end IU11122
