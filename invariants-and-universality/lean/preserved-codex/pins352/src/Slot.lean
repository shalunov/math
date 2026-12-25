import PinsBound351

open Set Function Filter Cardinal
open scoped Classical
namespace Pins.Family
noncomputable section
universe u x
variable {I P : Type u} [Preorder P]

/-- A dense partition labels a generic path by the unique cell it enters.
Cells may be indexed by an arbitrary type. -/
structure Slot (P I : Type u) [Preorder P] where
  cell : I → Set P
  lower : ∀ i, IsLowerSet (cell i)
  dense : ∀ p, ∃ q ≤ p, ∃ i, q ∈ cell i
  unique : ∀ i j p, p ∈ cell i → p ∈ cell j → i = j

namespace Slot
variable (c : Slot P I) [Nonempty I]

def read (a : Path P) : I :=
  if ex : ∃ i, a.Hit (c.cell i) then Classical.choose ex else Classical.choice inferInstance

theorem read_eq {a : Path P} {i : I} (h : a.Hit (c.cell i)) : c.read a = i := by
  have ex : ∃ j, a.Hit (c.cell j) := ⟨i,h⟩
  rw [read,dite_eq_left ex]
  obtain ⟨n,hn⟩ := Classical.choose_spec ex
  obtain ⟨m,hm⟩ := h
  exact c.unique _ _ (a.val (max n m)) (c.lower _ (a.down (le_max_left n m)) hn)
    (c.lower _ (a.down (le_max_right n m)) hm)

theorem enters : ∀ᶠ a in gen P, a.Hit (c.cell (c.read a)) := by
  have hd : DenseD {p | ∃ i, p ∈ c.cell i} :=
    ⟨fun _ _ h ⟨i,hi⟩ => ⟨i,c.lower i h hi⟩,c.dense⟩
  filter_upwards [gen_hit hd] with a ha
  obtain ⟨n,i,hi⟩ := ha
  have e : a.Hit (c.cell i) := ⟨n,hi⟩
  rwa [c.read_eq e]

/-- Combine the k-th dense test in each cell into one dense test on P.
There is no intersection of uncountably many generic events here. -/
theorem mix {f : I → Path P → Prop} (h : ∀ i, ∀ᶠ a in gen P, f i a) :
    ∀ᶠ a in gen P, f (c.read a) a := by
  choose d hd good using fun i => gen_iff.mp (h i)
  refine gen_iff.mpr ⟨fun n => {p | ∃ i, p ∈ c.cell i ∧ p ∈ d i n},?_,?_⟩
  · intro n
    constructor
    · rintro p q h ⟨i,hi,he⟩
      exact ⟨i,c.lower _ h hi,(hd i n).1 h he⟩
    · intro p
      obtain ⟨q,hq,i,hi⟩ := c.dense p
      obtain ⟨r,hr,he⟩ := (hd i n).2 q
      exact ⟨r,hr.trans hq,i,c.lower _ hr hi,he⟩
  · intro a ha
    apply good
    intro n
    obtain ⟨k,i,hi,he⟩ := ha n
    rw [c.read_eq (show a.Hit (c.cell i) from ⟨k,hi⟩)]
    exact ⟨k,he⟩

theorem mix_name {X : Type x} [MeasurableSpace X] (t : I → Path P → X)
    (ht : ∀ i, Name (t i)) : Name (fun a => t (c.read a) a) := by
  intro s hs
  choose d ld test using fun i => ht i s hs
  refine ⟨{p | ∃ i, p ∈ c.cell i ∧ p ∈ d i},
    fun _ _ h ⟨i,hi,he⟩ => ⟨i,c.lower _ h hi,ld i h he⟩,?_⟩
  filter_upwards [c.enters,c.mix (f := fun i a => t i a ∈ s ↔ a.Hit (d i)) test] with a ha h
  rw [h]
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨m,hm⟩ := ha
    exact ⟨max n m,c.read a,c.lower _ (a.down (le_max_right n m)) hm,
      ld _ (a.down (le_max_left n m)) hn⟩
  · rintro ⟨n,i,hi,he⟩
    rw [c.read_eq (show a.Hit (c.cell i) from ⟨n,hi⟩)]
    exact ⟨n,he⟩

variable {Q : Type u} [Preorder Q]

omit [Nonempty I] in
def fst : Slot (P × Q) I where
  cell i := Prod.fst ⁻¹' c.cell i
  lower i := fun _ _ h he => c.lower i h.1 he
  dense := by
    rintro ⟨p,q⟩
    obtain ⟨r,hr,i,hi⟩ := c.dense p
    exact ⟨(r,q),⟨hr,le_rfl⟩,i,hi⟩
  unique i j p := c.unique i j p.1

theorem mix_fst {f : I → Path (P × Q) → Prop}
    (h : ∀ i, ∀ᶠ a in gen (P × Q), f i a) :
    ∀ᶠ a in gen (P × Q), f (c.read a.fst) a := by
  filter_upwards [c.fst.mix h,gen_fst.eventually c.enters] with a ha hh
  have e : c.fst.read a = c.read a.fst := c.fst.read_eq hh
  exact e ▸ ha

end Slot
end
end Pins.Family

#print axioms Pins.Family.Slot.mix
#print axioms Pins.Family.Slot.mix_name
#print axioms Pins.Family.Slot.mix_fst
