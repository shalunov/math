import IUGregoryActualFreshMappedSyntaxInstruction

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

/-- The actual shared slot parameter is constructed without a
formula-address lookup table. Its one map is uniform across
every finite arity and every subsequent binder depth. -/
theorem OmegaStandard.actual_fresh_transport_parameter
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (base : ℕ) :
    ∃ param map,ModelsSetPair (rawMem E) param omega map ∧
      ModelsIndexGraph (rawMem E) nums (fun i=>nums (freshAbsoluteIndex base i)) map := by
  obtain ⟨map,hMap⟩ := H.actual_fresh_absolute_graph ext pair coll sep base
  obtain ⟨param,hParam⟩ := pair omega map
  exact ⟨param,map,hParam,hMap⟩

theorem actual_mapped_transport_raw_run
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega base target x param map : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (union : HasInternalUnion (rawMem E)) (ins : HasInternalInsert (rawMem E))
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (hParam : ModelsSetPair (rawMem E) param omega map)
    (slots : ∀ d,Fin (base+d)→Fin (target+d)) (scalar : ℕ→ℕ)
    (slotRead : ∀ d (i : Fin (base+d)),scalar i.val=(slots d i).val)
    (hMap : ModelsIndexGraph (rawMem E) nums (fun i=>nums (scalar i)) map)
    (valid : FixedLowerTypedMarkedKey E nums B base x) (access : Acc (rawMem E) x) :
    ∃ y w,(DeltaFormula.rawRunResultF DeltaFormula.freshMappedSyntaxInstructionF).realize
      (rawMem E) ![param,x,y,w] := by
  let R := rawMem E
  let q := DeltaFormula.freshMappedSyntaxInstructionF
  let down := DirectPhysicalChild R (nums 1) (nums 2) (nums 3)
  let good := FixedLowerTypedMarkedKey E nums B base
  have lower (p a : ℕ) (hp : good p) (ha : down a p) : good a :=
    FixedLowerTypedMarkedKey.below H parser hp ha
  have children (p : ℕ) (_ : Acc down p) (hp : good p) :
      ∃ c,∀ z,R z c ↔ down z p := by
    obtain ⟨d,typed,_⟩ := hp
    exact H.actual_typed_physical_childSet ins typed
  have atom (d p k l : ℕ) (args : Fin k→Fin (base+d))
      (stamp : TypedRawAtomTape (E:=E) nums p (nums 0) l args)
      (_ : RawBank.OriginalNumeralSymbol nums k l) :
      ∃ y w,RawMappedAtom R (nums 0) map p y w :=
    H.actual_mapped_atom_exists_of_index pair ins (slots d) scalar (slotRead d) hMap stamp
  have localStep (p : ℕ) (_ : Acc down p) (hp : good p) (c : ℕ)
      (hc : ∀ z,R z c ↔ down z p) (bank rows g : ℕ)
      (_ : RawRunChart R q param bank rows) (graph : RawRunGraphOn R c g)
      (_ : ∀ i,R i g→R i rows) : ∃ y w,q.realize R ![param,p,c,g,y,w] := by
    obtain ⟨y,w,h⟩ := FixedLowerTypedMarkedKey.native_local_of_atomic_witness
      H ext pair sep union parser (RawMappedAtom R (nums 0) map) atom hp hc graph
    exact ⟨y,w,(DeltaFormula.realize_freshMappedSyntaxInstructionF H ext hParam p c g y w).mpr h⟩
  obtain ⟨y,packet,bank,rows,hPair,hChart,hRead⟩ :=
    actual_bounded_run_exists_of_accessible_good_keys R coll sep union ins pair q param down
      good lower children localStep (directPhysicalChild_acc_of_raw_acc (nums 1) (nums 2) (nums 3) access) valid
  exact ⟨y,packet,(DeltaFormula.realize_rawRunResultF R q param x y packet).mpr ⟨bank,rows,hPair,hChart,hRead⟩⟩

/-- Every mapped result uses the given transport of the same tuple. -/
theorem actual_mapped_transport_raw_readback
    {D : Type u} {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary base target x y param map w : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (hParam : ModelsSetPair (rawMem E) param omega map)
    (slot : ∀ d,Fin (base+d)→Fin (target+d)) (scalar : ℕ→ℕ)
    (slotRead : ∀ d (i : Fin (base+d)),scalar i.val=(slot d i).val)
    (snocLaw : ∀ d (t : Fin (target+d)→D) a,Fin.snoc t a ∘ slot (d+1)=Fin.snoc (t∘slot d) a)
    (hMap : ModelsIndexGraph (rawMem E) nums (fun i=>nums (scalar i)) map)
    (access : Acc (rawMem E) x) (I : RelationTape D)
    (result : (DeltaFormula.rawRunResultF DeltaFormula.freshMappedSyntaxInstructionF).realize
      (rawMem E) ![param,x,y,w]) :
    SlotMappedTypedReadback E nums B base target slot I I x y := by
  let R := rawMem E
  let q := DeltaFormula.freshMappedSyntaxInstructionF
  let down := DirectPhysicalChild R (nums 1) (nums 2) (nums 3)
  let atomic := RawMappedAtom R (nums 0) map
  have domain p c g y w (hQ : q.realize R ![param,p,c,g,y,w]) : ∀ z,R z c→down z p :=
    ((DeltaFormula.realize_freshMappedSyntaxInstructionF H ext hParam p c g y w).mp hQ).dependencies
  have atom d x y w k l (args : Fin k→Fin (base+d))
      (stamp : TypedRawAtomTape (E:=E) nums x (nums 0) l args)
      (mark : RawBank.OriginalNumeralSymbol nums k l) (h : atomic x y w) :
      TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) target d y ∧
      B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (target+d) (y+4) ∧
      ∀ t : Fin (target+d)→D, OriginalPhysicalTrue (E:=E) nums target I d y t ↔
        OriginalPhysicalTrue (E:=E) nums base I d x (t∘slot d) := by
    have new := H.actual_mapped_atom_read_of_index (slot d) scalar (slotRead d) hMap stamp h
    refine ⟨.atomNode new,RawBank.mark_physical_atom parser new mark,?_⟩
    intro t
    rw [OriginalPhysicalTrue.atom_exact H tags hn hb hnb new I t,
      OriginalPhysicalTrue.atom_exact H tags hn hb hnb stamp I (t∘slot d)]
    exact Iff.rfl
  have step p c g y w (hQ : q.realize R ![param,p,c,g,y,w])
      (graph : RawRunGraphOn R c g)
      (small : ∀ z v,RawRunValue R g z v→SlotMappedTypedReadback E nums B base target slot I I z v) :
      SlotMappedTypedReadback E nums B base target slot I I p y :=
    SlotMappedTypedReadback.local_sound H parser tags hn hb hnb slot
      snocLaw atomic
      (fun _ _ _ h=>h.input_tag) atom
      ((DeltaFormula.realize_freshMappedSyntaxInstructionF H ext hParam p c g y w).mp hQ) graph small
  obtain ⟨bank,rows,_,hC,hR⟩ := (DeltaFormula.realize_rawRunResultF R q param x y w).mp result
  exact actual_bounded_run_sound_of_accessible_keys R q param down
    (SlotMappedTypedReadback E nums B base target slot I I) domain step
    (directPhysicalChild_acc_of_raw_acc (nums 1) (nums 2) (nums 3) access) bank rows hC y hR

theorem actual_fresh_transport_raw_run
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega base x param map : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (union : HasInternalUnion (rawMem E)) (ins : HasInternalInsert (rawMem E))
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (hParam : ModelsSetPair (rawMem E) param omega map)
    (hMap : ModelsIndexGraph (rawMem E) nums (fun i=>nums (freshAbsoluteIndex base i)) map)
    (valid : FixedLowerTypedMarkedKey E nums B base x) (access : Acc (rawMem E) x) :
    ∃ y w,(DeltaFormula.rawRunResultF DeltaFormula.freshMappedSyntaxInstructionF).realize
      (rawMem E) ![param,x,y,w] :=
  actual_mapped_transport_raw_run H ext pair coll sep union ins parser hParam
    (insertFreshArgumentSlot base) (freshAbsoluteIndex base)
    (fun d i=>(insertFreshArgumentSlot_val base d i).symm) hMap valid access

/-- All accepted outputs implement the very same fresh coordinate
under every binder. The older n-tuple is the actual restriction
of the new tuple, not an independently chosen assignment. -/
theorem actual_fresh_transport_raw_readback
    {D : Type u} {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary base x y param map w : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (hParam : ModelsSetPair (rawMem E) param omega map)
    (hMap : ModelsIndexGraph (rawMem E) nums (fun i=>nums (freshAbsoluteIndex base i)) map)
    (access : Acc (rawMem E) x) (I : RelationTape D)
    (result : (DeltaFormula.rawRunResultF DeltaFormula.freshMappedSyntaxInstructionF).realize
      (rawMem E) ![param,x,y,w]) :
    SlotMappedTypedReadback E nums B base (base+1) (insertFreshArgumentSlot base) I I x y :=
  actual_mapped_transport_raw_readback H ext parser tags hn hb hnb hParam
    (insertFreshArgumentSlot base) (freshAbsoluteIndex base)
    (fun d i=>(insertFreshArgumentSlot_val base d i).symm)
    (snoc_comp_insertFreshArgumentSlot base) hMap access I result

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actual_fresh_transport_raw_run
#print axioms InvariantsUniversality.GregoryFragment.actual_fresh_transport_raw_readback
