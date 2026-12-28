import SharpParsedSyntax
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- The exact internal bounded universe for finite-rank parser records.
A record is tagged syntax tables, a root rank table, and an internal root.
The finite tag set is a parameter; syntax wellformedness is a later
Separation on this *actual* universe. -/
theorem sharp_code_universe (V : ZFCModel.{0}) (Tags : V.obj) :
    ∃ P E R C, V.Product V.omega V.omega P ∧
      (∀ e, V.mem e E ↔ V.Map e Tags (V.power P)) ∧
      (∀ r, V.mem r R ↔ V.Map r V.omega V.omega) ∧
      (∀ c, V.mem c C ↔ ∃ e r i, V.Map e Tags (V.power P) ∧
         V.Map r V.omega V.omega ∧ V.mem i V.omega ∧
         c = V.ordered (V.ordered e r) i) := by
  obtain ⟨P,hP⟩ := V.cartesian V.omega V.omega
  obtain ⟨E,hE⟩ := V.map_space Tags (V.power P)
  obtain ⟨R,hR⟩ := V.map_space V.omega V.omega
  obtain ⟨G,hG⟩ := V.cartesian E R
  obtain ⟨C,hC⟩ := V.cartesian G V.omega
  refine ⟨P,E,R,C,hP,hE,hR,?_⟩
  intro c
  constructor
  · intro h
    obtain ⟨g,i,hg,hi,rfl⟩ := (hC _).mp h
    obtain ⟨e,r,he,hr,rfl⟩ := (hG _).mp hg
    exact ⟨e,r,i,(hE e).mp he,(hR r).mp hr,hi,rfl⟩
  · rintro ⟨e,r,i,he,hr,hi,rfl⟩
    exact (hC _).mpr ⟨_,i,(hG _).mpr ⟨e,r,(hE _).mpr he,(hR _).mpr hr,rfl⟩,hi,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
