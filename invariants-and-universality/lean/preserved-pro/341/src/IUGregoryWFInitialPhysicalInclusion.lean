import IUGregoryNormalizedActualWFPart
import IUGregoryTypedRawAtomTapeStock
import IUGregoryOriginalPhysicalLabels

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment

/-- For a readdressing of an actual downward-closed substructure,
both constituents of every actual pair remain correct in the
ambient raw membership relation, not just on chosen probes. -/
structure RawMembershipInitialEmbedding (E' E : ℕ→ℕ→Bool) where
  put : ℕ→ℕ
  injective : Injective put
  mem_iff : ∀ a b,rawMem E' a b ↔ rawMem E (put a) (put b)
  down : ∀ a b,rawMem E a (put b) → ∃ c,put c=a

namespace RawMembershipInitialEmbedding

variable {E' E : ℕ→ℕ→Bool} (f : RawMembershipInitialEmbedding E' E)

theorem lift_pair {p x y : ℕ} (h : ModelsSetPair (rawMem E') p x y) :
    ModelsSetPair (rawMem E) (f.put p) (f.put x) (f.put y) := by
  obtain ⟨s,t,hs,ht,hp⟩ := h
  have push1 {b c : ℕ} (hb : ∀ a,rawMem E' a b ↔ a=c) (a : ℕ) :
      rawMem E a (f.put b) ↔ a=f.put c := by
    constructor
    · intro ha
      obtain ⟨u,rfl⟩ := f.down a b ha
      exact congrArg f.put ((hb u).mp ((f.mem_iff u b).mpr ha))
    · rintro rfl
      exact (f.mem_iff c b).mp ((hb c).mpr rfl)
  have push2 {b c d : ℕ} (hb : ∀ a,rawMem E' a b ↔ a=c ∨ a=d) (a : ℕ) :
      rawMem E a (f.put b) ↔ a=f.put c ∨ a=f.put d := by
    constructor
    · intro ha
      obtain ⟨u,rfl⟩ := f.down a b ha
      exact ((hb u).mp ((f.mem_iff u b).mpr ha)).elim
        (fun e=>Or.inl (congrArg f.put e)) (fun e=>Or.inr (congrArg f.put e))
    · rintro (rfl|rfl)
      · exact (f.mem_iff c b).mp ((hb c).mpr (Or.inl rfl))
      · exact (f.mem_iff d b).mp ((hb d).mpr (Or.inr rfl))
  exact ⟨f.put s,f.put t,push1 hs,push2 ht,push2 hp⟩

theorem lift_indexGraph {I : Type} {idx val : I→ℕ} {g : ℕ}
    (h : ModelsIndexGraph (rawMem E') idx val g) :
    ModelsIndexGraph (rawMem E) (f.put∘idx) (f.put∘val) (f.put g) := by
  constructor
  · intro i
    obtain ⟨p,hp,hR⟩ := h.1 i
    exact ⟨f.put p,(f.mem_iff p g).mp hp,f.lift_pair hR⟩
  · intro p hp
    obtain ⟨r,rfl⟩ := f.down p g hp
    obtain ⟨i,hi⟩ := h.2 r ((f.mem_iff r g).mpr hp)
    exact ⟨i,f.lift_pair hi⟩

theorem lift_atom {old new : ℕ→ℕ} (hNums : ∀ n,f.put (new n)=old n)
    {p tag l k n : ℕ} {args : Fin k→Fin n}
    (h : TypedRawAtomTape (E:=E') new p tag l args) :
    TypedRawAtomTape (E:=E) old (f.put p) (f.put tag) (f.put l) args := by
  obtain ⟨g,⟨q,r,hq,hr,hR⟩,hg⟩ := h
  refine ⟨f.put g,⟨f.put q,f.put r,f.lift_pair hq,f.lift_pair hr,?_⟩,?_⟩
  · simpa only [hNums] using f.lift_pair hR
  · have a : f.put∘(fun i : Fin k=>new i)=(fun i : Fin k=>old i) := funext (fun i=>hNums i)
    have b : f.put∘(fun i : Fin k=>new (args i))=(fun i : Fin k=>old (args i)) :=
      funext (fun i=>hNums (args i))
    simpa only [a,b] using f.lift_indexGraph hg

theorem same_addressed_relation {D : Type} (R : RelationTape D)
    {old new : ℕ→ℕ} (hNums : ∀ n,f.put (new n)=old n) (hn : Injective new)
    {k l : ℕ} (t : Fin k→D) :
    addressEqualityTape new R k l t ↔ addressEqualityTape old R k (f.put l) t := by
  by_cases h : ∃ j,new j=l
  · let j := h.choose
    have e : new j=l := h.choose_spec
    have he : old j=f.put l := (hNums j).symm.trans (congrArg f.put e)
    have hi : ∀ n,old n=f.put l ↔ new n=l := by
      intro n
      constructor
      · intro hn
        exact f.injective ((hNums n).trans hn)
      · intro hn
        exact (hNums n).symm.trans (congrArg f.put hn)
    have H : ∃ n,old n=f.put l := ⟨j,he⟩
    have eq : H.choose=h.choose := hn (((hi H.choose).mp H.choose_spec).trans e.symm)
    unfold addressEqualityTape
    rw [dite_eq_left h,dite_eq_left H,eq]
  · have H : ¬∃ j,old j=f.put l := by
      rintro ⟨j,hj⟩
      exact h ⟨j,f.injective ((hNums j).trans hj)⟩
    simp [addressEqualityTape,h,H]

end RawMembershipInitialEmbedding

def NormalizedActualWFPart.initial_embedding {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (M : NormalizedActualWFPart E nums omega) :
    RawMembershipInitialEmbedding M.bits E where
  put a := (M.address a).val
  injective := fun _ _ h=>M.address.injective (Subtype.ext h)
  mem_iff := M.bits_read
  down := by
    intro a b h
    let xa : WFPart (rawMem E) := ⟨a,(M.address b).property.inv h⟩
    exact ⟨M.address.symm xa,congrArg Subtype.val (M.address.apply_symm_apply xa)⟩

end InvariantsUniversality.GregoryFragment
