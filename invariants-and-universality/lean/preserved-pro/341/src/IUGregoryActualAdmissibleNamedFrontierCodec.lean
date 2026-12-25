import IUGregoryActualAdmissibleNamedOccurrenceNegation
import IUGregoryActualRawSignedStructuralTableau
import IUGregoryActualRawPairRowExtensionality

open Function
universe frontierD

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin

abbrev NamedRawSite := Σ n : ℕ,ℕ × (Fin n→ℕ)
abbrev SignedRawSite := Bool × NamedRawSite

def RawNamedSiteCode {E : ℕ→ℕ→Bool} (nums : ℕ→ℕ) (site : NamedRawSite) (packet : ℕ) : Prop :=
  ∃ args graph,ModelsSetPair (rawMem E) packet site.2.1 args ∧
    ModelsSetPair (rawMem E) args (nums site.1) graph ∧
    ModelsIndexGraph (rawMem E) (fun i : Fin site.1=>nums i.val)
      (fun i=>nums (site.2.2 i)) graph

/-- Finite actual assignment graphs with the same index and value
rosters are literally the same raw object in the extensional ambient. -/
theorem physical_index_graph_unique
    {D : Type frontierD} {I : Type frontierD} {R : D→D→Prop}
    (ext : ∀ a b,(∀ z,R z a↔R z b)→a=b)
    {index value : I→D} {g h : D}
    (first : ModelsIndexGraph R index value g) (second : ModelsIndexGraph R index value h) :
    g=h := by
  have into {g h : D}
      (a : ModelsIndexGraph R index value g) (b : ModelsIndexGraph R index value h)
      (row : D) (inside : R row g) : R row h := by
    obtain ⟨i,formed⟩ := a.2 row inside
    obtain ⟨w,hw,other⟩ := b.1 i
    exact (formed.gammaPrefix_same_row ext other).symm ▸ hw
  exact ext _ _ fun row=>⟨into first second row,into second first row⟩

theorem rawNamedSiteCode_unique
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ}
    (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b)
    {site : NamedRawSite} {p q : ℕ}
    (hp : RawNamedSiteCode (E:=E) nums site p)
    (hq : RawNamedSiteCode (E:=E) nums site q) :
    p=q := by
  obtain ⟨a,g,pa,pg,gx⟩ := hp
  obtain ⟨b,h,qb,qh,hx⟩ := hq
  have eg : g=h := physical_index_graph_unique ext gx hx
  subst h
  have ea := pg.gammaPrefix_same_row ext qh
  subst b
  exact pa.gammaPrefix_same_row ext qb

/-- The code selects actual physical packets, not representatives of
formulas by their external equivalence. We can therefore graft proof
rules directly onto the identical old and new occurrences. -/
structure NamedRawFrontierCodec (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ) (yes no : ℕ) where
  packet : NamedRawSite→ℕ
  row : SignedRawSite→ℕ
  packet_exact : ∀ s,RawNamedSiteCode (E:=E) nums s (packet s)
  row_exact : ∀ s,ModelsSetPair (rawMem E) (row s) (if s.1 then yes else no) (packet s.2)

namespace NamedRawFrontierCodec

theorem actual_exists {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega yes no : ℕ}
    (H : OmegaStandard E nums omega)
    (pair : ∀ a b,∃ c,ModelsSetPair (rawMem E) c a b)
    (ins : HasInternalInsert (rawMem E)) : Nonempty (NamedRawFrontierCodec E nums yes no) := by
  have packets (s : NamedRawSite) : ∃ p,RawNamedSiteCode (E:=E) nums s p := by
    obtain ⟨n,p,t⟩ := s
    obtain ⟨graph,read,_⟩ := H.actual_namedAssignmentGraph_exists pair ins t
    obtain ⟨args,hArgs⟩ := pair (nums n) graph
    obtain ⟨packet,hP⟩ := pair p args
    exact ⟨packet,args,graph,hP,hArgs,read⟩
  choose packet hp using packets
  have rows (s : SignedRawSite) :
      ∃ r,ModelsSetPair (rawMem E) r (if s.1 then yes else no) (packet s.2) :=
    pair (if s.1 then yes else no) (packet s.2)
  choose row hr using rows
  exact ⟨⟨packet,row,hp,hr⟩⟩

theorem named_packet_canonical
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {yes no : ℕ} (C : NamedRawFrontierCodec E nums yes no)
    (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b)
    (s : NamedRawSite) {p : ℕ} (h : RawNamedSiteCode (E:=E) nums s p) :
    C.packet s=p :=
  rawNamedSiteCode_unique ext (C.packet_exact s) h

theorem signed_row_value_at_same_tuple
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {yes no omega : ℕ}
    (C : NamedRawFrontierCodec E nums yes no) (H : OmegaStandard E nums omega)
    (hSign : yes≠no) (B : RawBank) (wf : WellFounded B.Depends)
    {D : Type frontierD} (I : RelationTape D) (names : ℕ→D) (s : SignedRawSite) :
    RawSignedRowHolds (rawMem E) yes no
      (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names) (C.row s) ↔
      if s.1 then (B.markedSelectedFormula wf nums s.2.1 s.2.2.1).realize I (names ∘ s.2.2.2)
      else ¬(B.markedSelectedFormula wf nums s.2.1 s.2.2.1).realize I (names ∘ s.2.2.2) := by
  obtain ⟨sign,n,p,t⟩ := s
  obtain ⟨args,graph,hP,hA,hG⟩ := C.packet_exact ⟨n,p,t⟩
  have value := B.rawNamedOccurrenceValue_of_actual H wf I names t hP hA hG
  have row := C.row_exact (sign,⟨n,p,t⟩)
  cases sign
  · exact (rawSignedRowHolds_no hSign row).trans (not_congr value)
  · exact (rawSignedRowHolds_yes hSign row).trans value

end NamedRawFrontierCodec
end InvariantsUniversality.GregoryFragment.AdmissibleHenkin

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.NamedRawFrontierCodec.actual_exists
#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.NamedRawFrontierCodec.signed_row_value_at_same_tuple
