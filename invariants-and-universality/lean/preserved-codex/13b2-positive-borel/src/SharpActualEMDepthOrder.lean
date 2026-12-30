import SharpActualEMDepth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ b c : V.obj} {H H' : V.obj → Prop}
  {G : SharpEMDecoder V} {ρ σ : V.obj → V.obj}

/-- Every cap retained by a thinning has the same reading as before. -/
theorem SharpEMDepth.thin (dep : SharpEMDepth G A H ρ) (sub : ∀ i, H' i → H i) :
    SharpEMDepth G A H' ρ := by
  refine ⟨dep.ord,dep.strict,?_⟩
  intro x X i K t W Q D F T xi it ht
  exact dep.read x X i K t W Q D F T xi it (sub t ht)

/-- Test both functions at the return height of the second one, using
a single higher cap. Every assignment into the smaller input level is
also an assignment into the larger level. -/
private theorem emDepthBound (dep : SharpEMDepth G A H ρ) (alt : SharpEMDepth G A H σ)
    (og : V.Ordinal γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ)
    (oc : V.Ordinal c) (bc : V.mem b (V.succ c)) :
    V.mem (ρ b) (V.succ (σ c)) := by
  have ob := ord_mem (sharp_em_succ_ordinal oc) bc
  have os := alt.ord c oc
  have cs := alt.strict c oc
  have bs : V.mem b (σ c) := ((V.mem_succ _ _).mp bc).elim
    (os.1 _ cs b) (fun e => e.symm ▸ cs)
  obtain ⟨t,ht,st⟩ := sharp_actual_em_receiver_cofinal og tail.blocks _ os
  have st' : V.mem (σ c) (V.succ t) := (V.mem_succ _ _).mpr (.inl st)
  obtain ⟨_,_,_,_,_,f⟩ := sharp_actual_em_cut_at A ob
  obtain ⟨_,_,_,_,_,g⟩ := sharp_actual_em_cut_at A oc
  obtain ⟨_,_,_,_,_,k⟩ := sharp_actual_em_cut_at A os
  obtain ⟨_,_,_,_,_,h⟩ := sharp_actual_em_cut_at A (tail.ord _ ht).1
  have sub := (sharp_actual_em_canonical_prior ob oc bc f.1.2 g.1.2).1
  have ret := sharp_actual_em_order_last k.1.2
  have rows := (alt.read _ _ _ _ _ _ _ _ _ _ cs st' ht (sharp_actual_em_order_last g.1.2)
    ret h).mpr ((V.mem_succ _ _).mpr (.inr rfl))
  apply (dep.read _ _ _ _ _ _ _ _ _ _ bs st' ht (sharp_actual_em_order_last f.1.2) ret h).mp
  intro p d a y pc dc pd am fail
  exact rows p d a y pc dc pd (sharp_em_map_widen am sub) fail

theorem SharpEMDepth.monotone (dep : SharpEMDepth G A H ρ) (og : V.Ordinal γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ)
    (oc : V.Ordinal c) (bc : V.mem b c) : V.mem (ρ b) (V.succ (ρ c)) :=
  emDepthBound dep dep og tail oc ((V.mem_succ _ _).mpr (.inl bc))

theorem SharpEMDepth.unique (dep : SharpEMDepth G A H ρ) (alt : SharpEMDepth G A H σ)
    (og : V.Ordinal γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ)
    (ob : V.Ordinal b) : ρ b = σ b := by
  have bb : V.mem b (V.succ b) := (V.mem_succ _ _).mpr (.inr rfl)
  rcases (V.mem_succ _ _).mp (emDepthBound dep alt og tail ob bb) with rs|eq
  · rcases (V.mem_succ _ _).mp (emDepthBound alt dep og tail ob bb) with sr|eq
    · exact (IU16410.not_self V _ ((dep.ord _ ob).1 _ sr _ rs)).elim
    · exact eq.symm
  · exact eq

/-- A depth constructed on a thinner admissible tail agrees on all
ordinals with the original depth. -/
theorem SharpEMDepth.thin_unique (dep : SharpEMDepth G A H ρ) (alt : SharpEMDepth G A H' σ)
    (sub : ∀ i, H' i → H i) (og : V.Ordinal γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) H' (fun z => z = A) γ)
    (ob : V.Ordinal b) : ρ b = σ b :=
  (dep.thin sub).unique alt og tail ob

end IU13B2.Dyadic.InternalTree.Loom
