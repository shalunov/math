import IUPrintedErasureSimulationStock

universe u
namespace InvariantsUniversality.Chapter4.Interval.ErasureReflection
open Set Function
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000

def withTopRel {α : Type u} (R : α→α→Prop) : Option α→Option α→Prop
  | some a,some b => R a b
  | some _,none => True
  | none,_ => False

theorem withTopRel_wf {α : Type u} {R : α→α→Prop} (h : WellFounded R) :
    WellFounded (withTopRel R) := by
  have ih (x : α) : Acc (withTopRel R) (some x) := by
    induction x using h.induction with
    | h x ih =>
      apply Acc.intro
      intro y hy
      cases y with
      | none => exact False.elim hy
      | some z => exact ih z hy
  refine ⟨fun x=>?_⟩
  cases x with
  | some x => exact ih x
  | none =>
    apply Acc.intro
    intro y hy
    cases y with
    | none => exact False.elim hy
    | some z => exact ih z

def encodedRel {α : Type u} (R : α→α→Prop) (e : Option α→ℕ) (m n : ℕ) : Bool :=
  decide (∃ a b : Option α,e a=m ∧ e b=n ∧ withTopRel R a b)

theorem encodedRel_exact {α : Type u} (R : α→α→Prop) {e : Option α→ℕ}
    (he : Injective e) (a b : Option α) :
    decode (encodedRel R e) (e a) (e b) ↔ withTopRel R a b := by
  change decide (∃ a' b' : Option α,e a'=e a ∧ e b'=e b ∧ withTopRel R a' b')=true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨a',b',ha,hb,hr⟩
    rwa [he ha,he hb] at hr
  · exact fun hr=>⟨a,b,rfl,rfl,hr⟩

private def inverseOrTop {α : Type u} (e : Option α→ℕ) (n : ℕ) : Option α :=
  if h : ∃ a,e a=n then h.choose else none

private theorem inverseOrTop_encode {α : Type u} {e : Option α→ℕ} (he : Injective e)
    (a : Option α) : inverseOrTop e (e a)=a := by
  have h : ∃ b,e b=e a := ⟨a,rfl⟩
  rw [inverseOrTop,dite_eq_left h]
  exact he h.choose_spec

theorem encodedRel_wf {α : Type u} {R : α→α→Prop} (h : WellFounded R)
    {e : Option α→ℕ} (he : Injective e) :
    WellFounded (decode (encodedRel R e)) := by
  apply Subrelation.wf (r:=InvImage (withTopRel R) (inverseOrTop e)) _ (InvImage.wf _ (withTopRel_wf h))
  intro m n hr
  change decide (∃ a b : Option α,e a=m ∧ e b=n ∧ withTopRel R a b)=true at hr
  obtain ⟨a,b,rfl,rfl,hab⟩ := of_decide_eq_true hr
  change withTopRel R (inverseOrTop e (e a)) (inverseOrTop e (e b))
  rwa [inverseOrTop_encode he,inverseOrTop_encode he]

abbrev DescWords (w : RelCode) := {s : List ℕ // List.IsChain (decode w) s}

/-- The proof does not compare ordinal ranks. If the code of a
countable well-founded relation with one top admits a descent mapping
into the original relation, feed each current output back as its own
next source index. This would create a descending chain. -/
theorem encodedRel_noDescentMap {α : Type u} {R : α→α→Prop} (h : WellFounded R)
    {e : Option α→ℕ} (he : Injective e)
    (f : DescWords (encodedRel R e)→α)
    (hf : ∀ s : DescWords (encodedRel R e),∀ n (hn : List.IsChain (decode (encodedRel R e)) (n::s.1)),
      R (f ⟨n::s.1,hn⟩) (f s)) : False := by
  let w := encodedRel R e
  let D := DescWords w
  let Word (s : D) := List.IsChain (decode w) (e (some (f s))::s.1)
  let B := {s : D // Word s}
  let start : D := ⟨[e none],List.IsChain.singleton _⟩
  have hStart : Word start := by
    apply List.IsChain.cons_cons _ start.2
    exact (encodedRel_exact R he (some (f start)) none).2 trivial
  let step (s : B) : B := by
    let r : D := ⟨e (some (f s.1))::s.1.1,s.2⟩
    refine ⟨r,List.IsChain.cons_cons ?_ r.2⟩
    exact (encodedRel_exact R he (some (f r)) (some (f s.1))).2 (hf s.1 _ s.2)
  let seq : ℕ→B := fun n=>step^[n] ⟨start,hStart⟩
  have hSeq (n : ℕ) : R (f (seq (n+1)).1) (f (seq n).1) := by
    change R (f (step^[n+1] ⟨start,hStart⟩).1) (f (step^[n] ⟨start,hStart⟩).1)
    rw [Function.iterate_succ_apply']
    exact hf (seq n).1 _ (seq n).2
  let g : ℕ→α := fun n=>f (seq n).1
  obtain ⟨y,⟨n,rfl⟩,hy⟩ := h.has_min (range g) ⟨g 0,mem_range_self 0⟩
  exact hy _ (mem_range_self (n+1)) (hSeq n)

end
end InvariantsUniversality.Chapter4.Interval.ErasureReflection

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureReflection.encodedRel_noDescentMap
