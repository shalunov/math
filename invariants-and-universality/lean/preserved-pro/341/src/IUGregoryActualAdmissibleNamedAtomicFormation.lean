import IUGregoryActualAdmissibleNamedAtomicProjection
import IUGregoryActualAdmissibleNamedFrontierCodec
import IUGregoryActualAdmissibleEqualityWitness

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin

/-- Canonical atomic probe roots are themselves actual original
physical atoms at identity slots, not fresh abstract tape facts. -/
structure ActualNamedAtomProbes (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ) where
  eqRoot : ℕ
  eqTyped : TypedRawAtomTape (E:=E) nums eqRoot (nums 0) (nums 0) (id : Fin 2→Fin 2)
  relationRoot : ℕ→ℕ→ℕ
  relationTyped : ∀ k l,TypedRawAtomTape (E:=E) nums (relationRoot k l) (nums 0) (nums (l+1))
    (id : Fin k→Fin k)

theorem ActualNamedAtomProbes.actual_exists
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (pair : ∀ x y,∃ p,ModelsSetPair (rawMem E) p x y)
    (ins : HasInternalInsert (rawMem E)) : Nonempty (ActualNamedAtomProbes E nums) := by
  obtain ⟨eq,hEq⟩ := H.actual_numeral_argument_atom_tape (atom:=nums 0) (sym:=nums 0) pair ins
    (id : Fin 2→Fin 2)
  have each (k l : ℕ) : ∃ p,TypedRawAtomTape (E:=E) nums p (nums 0) (nums (l+1))
      (id : Fin k→Fin k) :=
    H.actual_numeral_argument_atom_tape (atom:=nums 0) (sym:=nums (l+1)) pair ins (id : Fin k→Fin k)
  choose relation typed using each
  exact ⟨⟨eq,hEq,relation,typed⟩⟩

namespace NamedRawFrontierCodec

theorem actual_atom_projection
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega yes no n k root symbol : ℕ}
    (H : OmegaStandard E nums omega) (C : NamedRawFrontierCodec E nums yes no)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b) (ins : HasInternalInsert (rawMem E))
    (t : Fin n→ℕ) (e : Fin k→Fin n)
    (stamp : TypedRawAtomTape (E:=E) nums root (nums 0) symbol e)
    (allowed : RawBank.OriginalNumeralSymbol nums k symbol) :
    ∃ input value,
      RawNamedAtomProjection (rawMem E) omega (nums 0) (nums 2) (C.packet ⟨n,root,t⟩)
        symbol (nums k) input value ∧
      ModelsIndexGraph (rawMem E) (fun i : Fin k=>nums i.val) (fun i=>nums (t (e i))) value := by
  obtain ⟨args,assignment,hP,hA,hG⟩ := C.packet_exact ⟨n,root,t⟩
  have atom := H.typed_marked_atom_is_actual stamp allowed
  obtain ⟨input,hFrame,hInput⟩ := stamp
  obtain ⟨value,move,read⟩ := H.actual_namedTupleComposition_exists pair ins e t hInput hG
  exact ⟨input,value,⟨root,args,nums n,assignment,hP,hA,(H.2.2 _).mpr ⟨n,rfl⟩,
    H.rawNamedAssignmentGraph_exact.mpr ⟨t,hG⟩,atom,hFrame,move⟩,read⟩

theorem actual_equality_witness
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega yes no n root ctx : ℕ}
    (H : OmegaStandard E nums omega) (C : NamedRawFrontierCodec E nums yes no)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b) (ins : HasInternalInsert (rawMem E))
    (t : Fin n→ℕ) (e : Fin 2→Fin n) (sign : Bool)
    (stamp : TypedRawAtomTape (E:=E) nums root (nums 0) (nums 0) e)
    (inside : rawMem E (C.row (sign,⟨n,root,t⟩)) ctx) :
    ∃ cert,RawEqualityWitness (rawMem E) omega (nums 0) (nums 1) (nums 2)
      (if sign then yes else no) ctx cert (nums (t (e 0))) (nums (t (e 1))) := by
  have allowed : RawBank.OriginalNumeralSymbol nums 2 (nums 0) := Or.inr ⟨rfl,rfl⟩
  obtain ⟨input,value,key,g⟩ := C.actual_atom_projection H pair ins t e stamp allowed
  obtain ⟨tail,hTail⟩ := pair input value
  obtain ⟨cert,hCert⟩ := pair (C.row (sign,⟨n,root,t⟩)) tail
  exact ⟨cert,C.row (sign,⟨n,root,t⟩),tail,input,value,C.packet ⟨n,root,t⟩,
    hCert,hTail,inside,C.row_exact (sign,⟨n,root,t⟩),key,g.1 0,g.1 1⟩

end NamedRawFrontierCodec
end InvariantsUniversality.GregoryFragment.AdmissibleHenkin

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.NamedRawFrontierCodec.actual_atom_projection
#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.NamedRawFrontierCodec.actual_equality_witness
