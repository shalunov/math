import SharpMarkedForceCuts
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj} {B : V.obj}

theorem sharp_marked_same_type_in_original_extension (M : Presentation O) (g : Generic O S)
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    (s t : Nat → V.obj)
    (sc : ∀ n, sharpLiteralConstructible V B (s n)) (tc : ∀ n, sharpLiteralConstructible V B (t n))
    (same : ∀ p, V.mem p M.carrier → ∀ f : Formula,
      sharpSat V B (sharpForceFrame M p s) f ↔ sharpSat V B (sharpForceFrame M p t) f)
    (f : Formula) :
    sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B) (g.name ∘ s) f ↔
      sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B) (g.name ∘ t) f := by
  have h := sharp_marked_actual_ordinary_truth M g pc lc f s sc
  have k := sharp_marked_actual_ordinary_truth M g pc lc f t tc
  refine h.trans (Iff.trans ?_ k.symm)
  refine exists_congr fun p => and_congr_right fun hp => ?_
  have pv := g.valid p hp
  exact (sharp_sat_force_compile M pc lc f s sc p pv).symm.trans
    ((same p ((M.valid p).mpr pv) (sharpForceSyntax f)).trans
      (sharp_sat_force_compile M pc lc f t tc p pv))

theorem sharp_marked_packet_names_in_original_extension (M : Presentation O) (g : Generic O S)
    {α X R β f B T k τ ρ ξ : V.obj}
    (h : Marked V α X R β f B T k (sharpForcingPacket M τ ρ ξ)) :
    sharpMarkedGenericImage M g B (g.name τ) ∧ sharpMarkedGenericImage M g B (g.name ρ) ∧
      sharpMarkedGenericImage M g B (g.name ξ) := by
  obtain ⟨_,_,tc,rc,xc⟩ := sharp_marked_original_forcing_data M h
  exact ⟨⟨τ,tc,rfl⟩,⟨ρ,rc,rfl⟩,⟨ξ,xc,rfl⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
