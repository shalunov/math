import IUGregoryActualAdmissibleNamedFrontierCodec
import IUGregoryActualAdmissibleNamedBinderPacket
import IUGregoryActualAdmissibleNamedConjunctionRule
import IUGregoryActualAdmissibleFreshContextBounded

universe moveD

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin.NamedRawFrontierCodec

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {yes no omega : ℕ}
variable (C : NamedRawFrontierCodec E nums yes no) (H : OmegaStandard E nums omega)
variable (ext : ∀ a b,(∀ x,rawMem E x a↔rawMem E x b)→a=b)

include ext in
theorem two_sites_same_args {n : ℕ} (t : Fin n→ℕ) (p q : ℕ) :
    ∃ args graph,
      ModelsSetPair (rawMem E) (C.packet ⟨n,p,t⟩) p args ∧
      ModelsSetPair (rawMem E) (C.packet ⟨n,q,t⟩) q args ∧
      ModelsSetPair (rawMem E) args (nums n) graph ∧
      ModelsIndexGraph (rawMem E) (fun i : Fin n=>nums i.val) (fun i=>nums (t i)) graph := by
  obtain ⟨a,g,hP,hA,hG⟩ := C.packet_exact ⟨n,p,t⟩
  obtain ⟨b,g',hQ,hB,hG'⟩ := C.packet_exact ⟨n,q,t⟩
  have sameGraph := physical_index_graph_unique ext hG hG'
  subst g'
  have sameArgs := hA.gammaPrefix_same_row ext hB
  subst b
  exact ⟨a,g,hP,hQ,hA,hG⟩

include H ext in
theorem actual_negation_move {n p q : ℕ} (t : Fin n→ℕ)
    (h : ModelsSetPair (rawMem E) p (nums 1) q) :
    RawNamedNegOccurrence (rawMem E) omega (nums 1) (C.packet ⟨n,p,t⟩) (C.packet ⟨n,q,t⟩) := by
  obtain ⟨args,graph,hP,hQ,hA,hG⟩ := C.two_sites_same_args ext t p q
  exact ⟨p,q,args,hP,hQ,h,nums n,graph,hA,(H.2.2 _).mpr ⟨n,rfl⟩,
    H.rawNamedAssignmentGraph_exact.mpr ⟨t,hG⟩⟩

include H ext in
/-- Expose the parent’s whole raw roster and prove that every chosen
child occurrence uses identically the parent’s assignment packet. -/
theorem actual_conjunction_moves {n p body : ℕ} (t : Fin n→ℕ)
    (h : ModelsSetPair (rawMem E) p (nums 3) body) :
    ∃ args,
      RawNamedConjunctionOccurrence (rawMem E) omega (nums 3) (C.packet ⟨n,p,t⟩) body args ∧
      ∀ q,ModelsSetPair (rawMem E) (C.packet ⟨n,q,t⟩) q args := by
  obtain ⟨args,graph,hP,hA,hG⟩ := C.packet_exact ⟨n,p,t⟩
  refine ⟨args,⟨p,hP,h,nums n,graph,hA,(H.2.2 _).mpr ⟨n,rfl⟩,
    H.rawNamedAssignmentGraph_exact.mpr ⟨t,hG⟩⟩,?_⟩
  intro q
  obtain ⟨args',_,parent,child,_,_⟩ := C.two_sites_same_args ext t p q
  exact (parent.components_unique hP).2 ▸ child

include H ext in
/-- The chosen natural name goes in exactly the last slot. The graph
formed by actual insertion agrees literally with the canonical child
assignment, by physical extensionality. -/
theorem actual_binder_move {n p q : ℕ} (t : Fin n→ℕ) (a : ℕ)
    (pair : ∀ x y,∃ c,ModelsSetPair (rawMem E) c x y)
    (ins : HasInternalInsert (rawMem E))
    (h : ModelsSetPair (rawMem E) p (nums 2) q) :
    RawNamedBinderOccurrence (rawMem E) omega (nums 2) (nums a)
      (C.packet ⟨n,p,t⟩) (C.packet ⟨n+1,q,Fin.snoc t a⟩) := by
  obtain ⟨args,old,hP,hA,hOld⟩ := C.packet_exact ⟨n,p,t⟩
  obtain ⟨args',new,hQ,hA',hNew⟩ := C.packet_exact ⟨n+1,q,Fin.snoc t a⟩
  obtain ⟨actual,code,hActual⟩ := H.actual_namedAssignmentGraph_snoc_exists pair ins a hOld
  have eq := physical_index_graph_unique ext hActual hNew
  subst actual
  have read := (DeltaFormula.realize_rawNamedBinderGraphF (rawMem E) 0 1 2 3 4 5
    (![omega,nums n,nums (n+1),nums a,old,new] : Fin 6→ℕ)).mp code
  exact ⟨p,args,q,args',hP,hQ,h,nums n,old,nums (n+1),new,hA,hA',
    (H.2.2 _).mpr ⟨n,rfl⟩,H.rawNamedAssignmentGraph_exact.mpr ⟨t,hOld⟩,read⟩

include H in
theorem actual_site_packet_is_fresh {n p : ℕ} (t : Fin n→ℕ) (a : ℕ)
    (safe : ∀ i,t i≠a) :
    RawOccurrenceFresh (rawMem E) (C.packet ⟨n,p,t⟩) (nums a) := by
  obtain ⟨args,graph,hP,hA,hG⟩ := C.packet_exact ⟨n,p,t⟩
  refine ⟨p,args,hP,nums n,graph,hA,?_⟩
  rintro ⟨row,k,hr,hRow⟩
  obtain ⟨i,hI⟩ := hG.2 row hr
  have e : a=t i := H.nat_injective (hRow.components_unique hI).2
  exact safe i e.symm

end InvariantsUniversality.GregoryFragment.AdmissibleHenkin.NamedRawFrontierCodec

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.NamedRawFrontierCodec.actual_binder_move
#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.NamedRawFrontierCodec.actual_site_packet_is_fresh
