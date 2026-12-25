import IUGregoryActualRawDoubleNamedSlotOmegaPacket

open Set Function
open scoped Classical
namespace InvariantsUniversality.GregoryFragment

abbrev doubleNamedOmegaValue (left : Bool) (base i : ℕ) : ℕ :=
  if left=true ∧ i<base then i else i+base

theorem doubleNamedSlot_val_eq_omegaValue (left : Bool) (base depth : ℕ) (i : Fin (base+depth)) :
    (doubleNamedSlot left base depth i).val = doubleNamedOmegaValue left base i.val :=
  doubleNamedSlot_val left base depth i

theorem rawDoubleNamedSlotEvidence_value {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ u,rawMem E u a ↔ rawMem E u b)→a=b)
    {left : Bool} {base bank i j : ℕ} (h : RawDoubleNamedSlotEvidence E nums left base bank i j) :
    j=doubleNamedOmegaValue left base i := by
  unfold RawDoubleNamedSlotEvidence at h
  unfold doubleNamedOmegaValue
  by_cases c : left=true ∧ i<base
  · rw [ite_eq_left c] at h ⊢
    exact h.symm
  · rw [ite_eq_right c] at h ⊢
    obtain ⟨_,_,cert⟩ := h
    exact H.actual_rawNatAddCertificate_sound ext cert

namespace DeltaFormula

def rawDoubleNamedSlotOmegaGraphF {n : ℕ} (left : Bool)
    (om base graph bank : Fin n) : DeltaFormula n :=
  rawDoubleNamedSlotGraphF left om base om om graph bank

theorem realize_rawDoubleNamedSlotOmegaGraphF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ u,rawMem E u a ↔ rawMem E u b)→a=b)
    {n : ℕ} (left : Bool) (om base graph bank : Fin n) (v : Fin n→ℕ) (baseN : ℕ)
    (hOm : v om=omega) (hBase : v base=nums baseN) :
    (rawDoubleNamedSlotOmegaGraphF left om base graph bank).realize (rawMem E) v ↔
      RawDoubleNamedSlotDomainRead E nums left baseN (v graph) (v bank) (fun _=>True) (fun _=>True) := by
  have read (x : ℕ) : rawMem E x (v om) ↔ ∃ i, True ∧ x=nums i := by
    rw [hOm]
    exact (H.2.2 x).trans ⟨fun ⟨i,e⟩=>⟨i,True.intro,e⟩,fun ⟨i,_,e⟩=>⟨i,e⟩⟩
  exact realize_rawDoubleNamedSlotGraphF_domains H ext left om base om om graph bank v baseN
    hOm hBase (fun _=>True) (fun _=>True) read read

end DeltaFormula

namespace OmegaStandard

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ} (H : OmegaStandard E nums omega)
include H

theorem rawDoubleNamedSlotOmegaGraphOn {left : Bool} {base graph bank : ℕ}
    (read : RawDoubleNamedSlotDomainRead E nums left base graph bank (fun _=>True) (fun _=>True)) :
    RawRunGraphOn (rawMem E) omega graph := by
  refine ⟨?_ ,?_⟩
  · intro row hr
    obtain ⟨i,j,_,_,p,_⟩ := read.2 row hr
    exact ⟨nums i,nums j,(H.2.2 _).mpr ⟨i,rfl⟩,p⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (H.2.2 x).mp hx
    obtain ⟨j,_,h⟩ := read.1 i True.intro
    exact ⟨nums j,h⟩

theorem rawDoubleNamedSlotOmegaGraph_modelsIndexGraph
    (ext : ∀ a b,(∀ u,rawMem E u a ↔ rawMem E u b)→a=b)
    {left : Bool} {base graph bank : ℕ}
    (read : RawDoubleNamedSlotDomainRead E nums left base graph bank (fun _=>True) (fun _=>True)) :
    ModelsIndexGraph (rawMem E) nums (fun i=>nums (doubleNamedOmegaValue left base i)) graph := by
  refine ⟨?_ ,?_⟩
  · intro i
    obtain ⟨j,_,row,hRow,p⟩ := read.1 i True.intro
    obtain ⟨i',j',_,_,q,e⟩ := read.2 row hRow
    have m := p.components_unique q
    have hi : i=i' := H.nat_injective m.1
    have hj : j=j' := H.nat_injective m.2
    subst i'
    subst j'
    have value := rawDoubleNamedSlotEvidence_value H ext e
    exact ⟨row,hRow,by rw [value] at p; exact p⟩
  · intro row hRow
    obtain ⟨i,j,_,_,p,e⟩ := read.2 row hRow
    have value := rawDoubleNamedSlotEvidence_value H ext e
    exact ⟨i,by rw [value] at p; exact p⟩

theorem actual_rawDoubleNamedSlotOmegaPacket_exists
    (ext : ∀ a b,(∀ u,rawMem E u a ↔ rawMem E u b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (ins : HasInternalInsert (rawMem E)) (left : Bool) (base i : ℕ) :
    ∃ packet, RawDoubleNamedSlotOmegaPacket E nums left base i packet := by
  let R := rawMem E
  let j := doubleNamedOmegaValue left base i
  obtain ⟨cert,hcert⟩ := H.actual_rawNatAddCertificate_exists ext pair ins i base
  obtain ⟨certRow,hCertRow⟩ := pair (nums i) cert
  obtain ⟨one,hOne⟩ := ins certRow (nums 0)
  have single (r : ℕ) : R r one ↔ r=certRow := by
    unfold R; rw [hOne]
    exact ⟨fun h=>h.elim id (fun h=>False.elim (Bool.false_ne_true ((H.1 r).symm.trans h))),Or.inl⟩
  obtain ⟨graphRow,hGraphRow⟩ := pair (nums i) (nums j)
  obtain ⟨tail,hTail⟩ := pair certRow one
  obtain ⟨packet,hPacket⟩ := pair graphRow tail
  refine ⟨packet,graphRow,tail,hPacket,certRow,one,hTail,single,⟨cert,hCertRow⟩,j,hGraphRow,?_⟩
  unfold RawDoubleNamedSlotEvidence
  by_cases h : left=true ∧ i<base
  · rw [ite_eq_left h]
    exact (ite_eq_left h).symm
  · rw [ite_eq_right h]
    exact ⟨cert,⟨certRow,(single _).mpr rfl,hCertRow⟩,by
      simpa only [j,doubleNamedOmegaValue,ite_eq_right h] using hcert⟩

/-- Strongly collect one real packet for every actual natural.
First projection is the graph; the first component of each
second projection is the matching certificate graph. Both
projections come from the same verified collection. -/
theorem actual_rawDoubleNamedSlotOmegaGraph_read_exists
    (ext : ∀ a b,(∀ u,rawMem E u a ↔ rawMem E u b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (ins : HasInternalInsert (rawMem E)) (coll : CollectsBoundedOverTuple (rawMem E))
    (sep : SeparatesBoundedPredicates (rawMem E)) (union : HasInternalUnion (rawMem E))
    (left : Bool) (base : ℕ) :
    ∃ graph bank, RawDoubleNamedSlotDomainRead E nums left base graph bank (fun _=>True) (fun _=>True) := by
  let R := rawMem E
  let q : DeltaFormula 4 := DeltaFormula.rawDoubleShiftOmegaPacketF left 0 1 2 3
  let params : Fin 2→ℕ := ![omega,nums base]
  have exactPacket (i e : ℕ) :
      q.realize R (Fin.append params ![nums i,e]) ↔ RawDoubleNamedSlotOmegaPacket E nums left base i e := by
    have eq : Fin.append params (![nums i,e] : Fin 2→ℕ) =
        (![omega,nums base,nums i,e] : Fin 4→ℕ) := by
      funext z
      fin_cases z <;> rfl
    rw [eq]
    exact DeltaFormula.realize_rawDoubleShiftOmegaPacketF H ext left 0 1 2 3
      ![omega,nums base,nums i,e] rfl rfl rfl
  obtain ⟨pool,hCov,hUsed⟩ := collects_strongly_bounded_tuple_of_collection_and_separation
    R coll sep 2 q params omega (fun x hx => by
      obtain ⟨i,rfl⟩ := (H.2.2 x).mp hx
      obtain ⟨e,p⟩ := H.actual_rawDoubleNamedSlotOmegaPacket_exists ext pair ins left base i
      exact ⟨e,(exactPacket i e).mpr p⟩)
  obtain ⟨graph,hGraph⟩ := actual_pair_first_projection_of_separation R sep union pool
  obtain ⟨tails,hTails⟩ := actual_pair_second_projection_of_separation R sep union pool
  obtain ⟨bank,hBank⟩ := actual_pair_first_projection_of_separation R sep union tails
  refine ⟨graph,bank,?_ ,?_⟩
  · intro i _
    obtain ⟨e,he,hq⟩ := hCov (nums i) ((H.2.2 _).mpr ⟨i,rfl⟩)
    obtain ⟨row,tail,p,_,_,_,_,_,j,hRow,_⟩ := (exactPacket i e).mp hq
    exact ⟨j,True.intro,row,(hGraph row).mpr ⟨e,he,tail,p⟩,hRow⟩
  · intro row hr
    obtain ⟨e,he,tail,p⟩ := (hGraph row).mp hr
    obtain ⟨x,hx,hq⟩ := hUsed e he
    obtain ⟨i,rfl⟩ := (H.2.2 x).mp hx
    obtain ⟨row',tail',p',certRow,one,hOne,single,_,j,hRow,read⟩ := (exactPacket i e).mp hq
    obtain ⟨sameRow,sameTail⟩ := p.components_unique p'
    subst row'
    subst tail'
    have hasTail : R tail tails := (hTails tail).mpr ⟨e,he,row,p⟩
    have hasCert : R certRow bank := (hBank certRow).mpr ⟨tail,hasTail,one,hOne⟩
    refine ⟨i,j,True.intro,True.intro,hRow,?_⟩
    unfold RawDoubleNamedSlotEvidence at read ⊢
    by_cases c : left=true ∧ i<base
    · rw [ite_eq_left c] at read ⊢
      exact read
    · rw [ite_eq_right c] at read ⊢
      obtain ⟨cert,⟨r,hr,hPair⟩,hAdd⟩ := read
      have er : r=certRow := (single r).mp hr
      subst r
      exact ⟨cert,⟨certRow,hasCert,hPair⟩,hAdd⟩

theorem actual_rawDoubleNamedSlotOmegaGraph_bounded_exists
    (ext : ∀ a b,(∀ u,rawMem E u a ↔ rawMem E u b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (ins : HasInternalInsert (rawMem E)) (coll : CollectsBoundedOverTuple (rawMem E))
    (sep : SeparatesBoundedPredicates (rawMem E)) (union : HasInternalUnion (rawMem E))
    (left : Bool) (base : ℕ) :
    ∃ graph bank, RawRunGraphOn (rawMem E) omega graph ∧
      ModelsIndexGraph (rawMem E) nums (fun i=>nums (doubleNamedOmegaValue left base i)) graph ∧
      (DeltaFormula.rawDoubleNamedSlotOmegaGraphF left 0 1 2 3).realize (rawMem E)
        (![omega,nums base,graph,bank] : Fin 4→ℕ) := by
  obtain ⟨graph,bank,read⟩ := H.actual_rawDoubleNamedSlotOmegaGraph_read_exists
    ext pair ins coll sep union left base
  let v : Fin 4→ℕ := ![omega,nums base,graph,bank]
  exact ⟨graph,bank,H.rawDoubleNamedSlotOmegaGraphOn read,H.rawDoubleNamedSlotOmegaGraph_modelsIndexGraph ext read,
    (DeltaFormula.realize_rawDoubleNamedSlotOmegaGraphF H ext left 0 1 2 3 v base rfl rfl).mpr read⟩

end OmegaStandard
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_rawDoubleNamedSlotOmegaGraph_bounded_exists
