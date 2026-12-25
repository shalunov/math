import IUGregoryWFInitialPhysicalInclusion

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment
namespace RawMembershipInitialEmbedding

variable {E' E : ℕ→ℕ→Bool} (f : RawMembershipInitialEmbedding E' E)

/-- The actual Kuratowski components of a set in the initial image
have genuine preimages, including both intermediate wrapper sets. -/
theorem pull_pair {p x y : ℕ}
    (h : ModelsSetPair (rawMem E) (f.put p) (f.put x) (f.put y)) :
    ModelsSetPair (rawMem E') p x y := by
  obtain ⟨s,t,hs,ht,hp⟩ := h
  obtain ⟨s',rfl⟩ := f.down s p ((hp s).mpr (Or.inl rfl))
  obtain ⟨t',rfl⟩ := f.down t p ((hp t).mpr (Or.inr rfl))
  refine ⟨s',t',?_,?_,?_⟩
  · intro a
    exact (f.mem_iff a s').trans ((hs (f.put a)).trans f.injective.eq_iff)
  · intro a
    exact (f.mem_iff a t').trans ((ht (f.put a)).trans
      (or_congr f.injective.eq_iff f.injective.eq_iff))
  · intro a
    exact (f.mem_iff a p).trans ((hp (f.put a)).trans
      (or_congr f.injective.eq_iff f.injective.eq_iff))

theorem pair_iff {p x y : ℕ} :
    ModelsSetPair (rawMem E') p x y ↔ ModelsSetPair (rawMem E) (f.put p) (f.put x) (f.put y) :=
  ⟨f.lift_pair,f.pull_pair⟩

/-- Both constituents of a pair under a represented parent are in the
initial image, because actual membership paths reach them. This is also
usable for an ambient child not already supplied with a normalized id. -/
theorem pair_components_in_image {p a b : ℕ}
    (h : ModelsSetPair (rawMem E) (f.put p) a b) :
    (∃ i,f.put i=a) ∧ (∃ j,f.put j=b) := by
  obtain ⟨s,t,hs,ht,hp⟩ := h
  obtain ⟨s',rfl⟩ := f.down s p ((hp s).mpr (Or.inl rfl))
  obtain ⟨t',rfl⟩ := f.down t p ((hp t).mpr (Or.inr rfl))
  exact ⟨f.down a s' ((hs a).mpr rfl),f.down b t' ((ht b).mpr (Or.inr rfl))⟩

theorem pull_indexGraph {I : Type} {idx val : I→ℕ} {g : ℕ}
    (h : ModelsIndexGraph (rawMem E) (f.put∘idx) (f.put∘val) (f.put g)) :
    ModelsIndexGraph (rawMem E') idx val g := by
  constructor
  · intro i
    obtain ⟨p,hp,hP⟩ := h.1 i
    obtain ⟨r,rfl⟩ := f.down p g hp
    exact ⟨r,(f.mem_iff r g).mpr hp,f.pull_pair hP⟩
  · intro p hp
    obtain ⟨i,hP⟩ := h.2 (f.put p) ((f.mem_iff p g).mp hp)
    exact ⟨i,f.pull_pair hP⟩

/-- Pull back the entire physical atom, including all inner frame
wrappers and the actual numeral-to-argument value graph. The
original numeric argument map is not changed. -/
theorem pull_atom {new old : ℕ→ℕ} (hN : ∀ n,f.put (new n)=old n)
    {p tag l k n : ℕ} {args : Fin k→Fin n}
    (h : TypedRawAtomTape (E:=E) old (f.put p) (f.put tag) (f.put l) args) :
    TypedRawAtomTape (E:=E') new p tag l args := by
  obtain ⟨g,⟨q,r,hq,hr,hR⟩,hg⟩ := h
  obtain ⟨q',rfl⟩ := (f.pair_components_in_image hq).2
  obtain ⟨r',rfl⟩ := (f.pair_components_in_image hr).2
  obtain ⟨g',rfl⟩ := (f.pair_components_in_image hR).2
  refine ⟨g',⟨q',r',f.pull_pair hq,f.pull_pair hr,?_⟩,?_⟩
  · apply f.pull_pair
    simpa only [hN] using hR
  · apply f.pull_indexGraph
    have e : f.put∘(fun i : Fin k=>new i)=(fun i : Fin k=>old i) := funext (fun i=>hN i)
    have v : f.put∘(fun i : Fin k=>new (args i))=(fun i : Fin k=>old (args i)) :=
      funext (fun i=>hN (args i))
    simpa only [e,v] using hg

/-- When only the root is already named in the initial part, the atom
symbol itself also has an actual normalized address. -/
theorem atom_symbol_in_image {old : ℕ→ℕ} {p tag sym k n : ℕ} {args : Fin k→Fin n}
    (h : TypedRawAtomTape (E:=E) old (f.put p) tag sym args) : ∃ l,f.put l=sym := by
  obtain ⟨g,⟨q,r,hq,hr,hR⟩,_⟩ := h
  obtain ⟨q',rfl⟩ := (f.pair_components_in_image hq).2
  exact (f.pair_components_in_image hr).1

end RawMembershipInitialEmbedding
end InvariantsUniversality.GregoryFragment
