import MBV.TailSplice

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name
variable {P I J : Type u} [Preorder P] {b : I → Cardinal.{u}}

/-- Universal graph names in all coordinates give one fixed tuple.
The original condition already works simultaneously. -/
theorem singleton_tuple
    (h : ∀ i, ∃ H : Name (PosetRO P), UniversalName (ordLabel (b i).ord) H)
    (d : PosetRO P) : TupleCover P PUnit.{u+1} b d := by
  choose H hH using h
  refine ⟨fun _ => H,fun _ i => (hH i).1,?_⟩
  intro c U hU p _ hp
  choose g hg using fun i => (hH i).2 c (U i) (hU i)
  exact ⟨p,le_rfl,PUnit.unit,g,fun i => (hg i).shrink hp⟩

/-- On a nonzero piece even the all-empty tuple requires a host index. -/
theorem TupleCover.nonempty {d : PosetRO P} (h : TupleCover P J b d)
    (hd : d ≠ ⊥) : Nonempty J := by
  obtain ⟨_,_,cover⟩ := h
  have hp : ∃ p : P, condition p ≤ d := by
    by_contra hn
    exact hd (bot_unique (fun p hpd => (hn ⟨p,(condition_le_iff _ _).2 hpd⟩).elim))
  obtain ⟨p,hp⟩ := hp
  let A (i : I) : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage (b i)) :=
    ⟨fun _ _ => ⊥,fun _ _ => rfl,fun _ => rfl⟩
  obtain ⟨_,_,j,_⟩ := cover ⊤ (fun i => (A i).readGraph (ordLabel (b i).ord))
    (fun i => graph_actual (ordLabel_inj _) _) p hp le_top
  exact ⟨j⟩

theorem TupleCover.restrict {c d : PosetRO P} (h : TupleCover P J b d)
    (hd : c ≤ d) : TupleCover P J b c := by
  obtain ⟨D,hD,cover⟩ := h
  exact ⟨D,hD,fun a U hU p hp => cover a U hU p (hp.trans hd)⟩

#check singleton_tuple
#check TupleCover.nonempty
#check TupleCover.restrict
#print axioms singleton_tuple
#print axioms TupleCover.nonempty
#print axioms TupleCover.restrict
end MixedBV
end
