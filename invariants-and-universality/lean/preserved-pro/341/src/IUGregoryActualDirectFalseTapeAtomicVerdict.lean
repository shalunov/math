import IUGregoryActualDirectFalseTapeAtomic
import IUGregoryActualFalseOriginalTapeProfile

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

/-- The genuine numerical verdict at a typed marked atomic root
is either zero or one, and one is exactly truth on the fixed
all-relations-false tape with the same actual assignment. -/
theorem OmegaStandard.false_tape_atomic_read_sound
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega unary base d p k l env sign : ℕ}
    (H : OmegaStandard E nums omega)
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    {args : Fin k→Fin (base+d)} (t : Fin (base+d)→ℕ)
    (stamp : TypedRawAtomTape (E:=E) nums p (nums 0) l args)
    (label : RawBank.OriginalNumeralSymbol nums k l)
    (tuple : ModelsIndexGraph (rawMem E) (fun i : Fin (base+d)=>nums i) (fun i=>nums (t i)) env)
    (h : RawFalseTapeAtomicRead (rawMem E) (nums 0) (nums 1) (nums 2) p env sign) :
    (sign=nums 0 ∨ sign=nums 1) ∧
      (sign=nums 1 ↔ OriginalPhysicalTrue (E:=E) nums base
        (addressEqualityTape nums (falseOriginalTape ℕ)) d p t) := by
  let R := rawMem E
  let I := addressEqualityTape nums (falseOriginalTape ℕ)
  have zeroNeOne : nums 0≠nums 1 := fun e=>(by decide : 0≠1) (H.nat_injective e)
  have atomRead := OriginalPhysicalTrue.atom_exact H tags hn hb hnb stamp I t
  obtain ⟨oldArgs,hFrame,hArgs⟩ := stamp
  obtain ⟨sym,arity,args',f,computed⟩ := h
  obtain ⟨_,rfl,rfl,rfl⟩ := hFrame.fields_unique f
  rcases label with ⟨j,rfl⟩|⟨rfl,rfl⟩
  · have different : nums (j+1)≠nums 0 := fun e=>Nat.succ_ne_zero _ (H.nat_injective e)
    have isFalse : ¬I k (nums (j+1)) (t∘args) := fun h=>
      (addressEqualityTape_at nums H.nat_injective (falseOriginalTape ℕ) (j+1) (t∘args)).mp h
    rcases computed with ⟨eq,_,_⟩|⟨_,out⟩
    · exact (different eq).elim
    · refine ⟨Or.inl out,?_⟩
      rw [atomRead,out]
      exact ⟨fun h=>(zeroNeOne h).elim,fun h=>(isFalse h).elim⟩
  · rcases computed with ⟨_,_,read⟩|⟨wrong,_⟩
    · obtain ⟨a,b,x,y,ha,hb',hx,hy,bit⟩ := read
      have inj {n : ℕ} : Injective (fun i : Fin n=>nums i) := fun i j e=>Fin.ext (H.nat_injective e)
      have ea := (hArgs.runValue_iff inj (0:Fin 2) a).mp ha
      have eb := (hArgs.runValue_iff inj (1:Fin 2) b).mp hb'
      have ex := (tuple.runValue_iff inj (args (0:Fin 2)) x).mp (ea ▸ hx)
      have ey := (tuple.runValue_iff inj (args (1:Fin 2)) y).mp (eb ▸ hy)
      have realEq : I 2 (nums 0) (t∘args) ↔ x=y := by
        rw [ex,ey,H.nat_injective.eq_iff]
        exact addressEqualityTape_at nums H.nat_injective (falseOriginalTape ℕ) 0 (t∘args)
      rcases bit with ⟨isEq,out⟩|⟨notEq,out⟩
      · exact ⟨Or.inr out,⟨fun _=>atomRead.mpr (realEq.mpr isEq),fun _=>out⟩⟩
      · refine ⟨Or.inl out,?_⟩
        rw [atomRead,realEq,out]
        exact ⟨fun h=>(zeroNeOne h).elim,fun h=>(notEq h).elim⟩
    · exact wrong.elim (fun h=>(h rfl).elim) (fun h=>(h rfl).elim)

/-- Produce a genuine actual atomic verdict. The computation
consults only the physical argument graph and the current real
finite numeric assignment. -/
theorem OmegaStandard.false_tape_atomic_read_exists
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega base d p k l env : ℕ}
    (H : OmegaStandard E nums omega)
    {args : Fin k→Fin (base+d)} (t : Fin (base+d)→ℕ)
    (stamp : TypedRawAtomTape (E:=E) nums p (nums 0) l args)
    (label : RawBank.OriginalNumeralSymbol nums k l)
    (tuple : ModelsIndexGraph (rawMem E) (fun i : Fin (base+d)=>nums i) (fun i=>nums (t i)) env) :
    ∃ sign,RawFalseTapeAtomicRead (rawMem E) (nums 0) (nums 1) (nums 2) p env sign := by
  obtain ⟨g,hFrame,hArgs⟩ := stamp
  rcases label with ⟨j,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨nums 0,_,nums k,g,hFrame,Or.inr
      ⟨Or.inl (fun e=>Nat.succ_ne_zero _ (H.nat_injective e)),rfl⟩⟩
  · let a := args (0:Fin 2)
    let b := args (1:Fin 2)
    have ha : RawRunValue (rawMem E) g (nums 0) (nums a) := hArgs.1 0
    have hb : RawRunValue (rawMem E) g (nums 1) (nums b) := hArgs.1 1
    have hx : RawRunValue (rawMem E) env (nums a) (nums (t a)) := tuple.1 a
    have hy : RawRunValue (rawMem E) env (nums b) (nums (t b)) := tuple.1 b
    by_cases equal : nums (t a)=nums (t b)
    · exact ⟨nums 1,nums 0,nums 2,g,hFrame,Or.inl
        ⟨rfl,rfl,_,_,_,_,ha,hb,hx,hy,Or.inl ⟨equal,rfl⟩⟩⟩
    · exact ⟨nums 0,nums 0,nums 2,g,hFrame,Or.inl
        ⟨rfl,rfl,_,_,_,_,ha,hb,hx,hy,Or.inr ⟨equal,rfl⟩⟩⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.false_tape_atomic_read_sound
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.false_tape_atomic_read_exists
