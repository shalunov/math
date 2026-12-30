import B2MarkedRelation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {G : SharpEMDecoder V} {C E S D' F' T' n d j : V.obj}

theorem tupleAssignment.insert_mark {i z t : V.obj} (fr : sharpEMTicketFrame V A U C E S)
    (tr : V.isTrans U) (gi : V.mem γ i) (gu : V.mem γ U)
    (zm : V.Map z n U) (tm : V.Map t n U)
    (old : ∀ a b, V.Map a V.omega U → V.Map b V.omega U → tupleAssignment V i n z t a b →
      ∀ c, V.mem c C → (V.atPair S c a ↔ V.atPair S c b)) :
    ∀ a b, sharpEMReadPair V A U i n z t a b →
      ∀ c, V.mem c C → (V.atPair S c a ↔ V.atPair S c b) := by
  obtain ⟨G⟩ := sharp_actual_em_decoder V
  have cc := sharp_actual_em_internal_frame_codes G fr
  obtain ⟨R,r⟩ := sharp_actual_em_cross_front_rel i zm tm
  obtain ⟨L,l⟩ := sharp_actual_em_cross_front_rel (V.adjoin i A) zm tm
  have seed : V.atPair R γ γ := (r.2 _ _ gu gu).mpr (.inl ⟨rfl,gi⟩)
  have base : sharpEMCross V G.C U U S S R := by
    intro a b am bm p c d
    refine old _ _ am bm ?_ c (cc.symm ▸ d)
    intro j w
    rcases (r.2 _ _ (am.2 _ w).1 (bm.2 _ w).1).mp (p _ w) with q|⟨h,m,e,f⟩
    · exact .inl q
    exact .inr ⟨h,m,e.symm,f.symm⟩
  have o : sharpEMCross V G.C U U S S L := by
    apply columnBody.extend G fr fr tr tr base ⟨γ,γ,gu,gu,seed⟩
    intro x y u v h
    rcases (l.2 _ _ u v).mp h with ⟨e,a⟩|q
    · rcases (V.adjoin_iff _ _ _).mp a with b|g
      · exact .inl ((r.2 _ _ u v).mpr (.inl ⟨e,b⟩))
      exact .inr ⟨g,e.symm.trans g⟩
    exact .inl ((r.2 _ _ u v).mpr (.inr q))
  rintro a b ⟨am,bm,p⟩ c d
  refine o a b am bm ?_ c (cc ▸ d)
  intro j w
  apply (l.2 _ _ (am.2 _ w).1 (bm.2 _ w).1).mpr
  exact (p j w).imp (fun h => ⟨h.1,(V.adjoin_iff _ _ _).mpr h.2.symm⟩) id

end IU13B2.Dyadic.InternalTree.Loom
