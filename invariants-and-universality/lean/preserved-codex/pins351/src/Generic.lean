import IUGregoryActualPrintedCountabilityHullCodeFreeEndpoint
import Mathlib.SetTheory.Cardinal.Aleph

open Set Filter Function
open scoped Classical

namespace Pins
noncomputable section
universe u v w
variable {P : Type u} {Q : Type v} {R : Type w} [Preorder P] [Preorder Q] [Preorder R]

structure Path (P : Type u) [Preorder P] where
  val : ℕ → P
  down : Antitone val

def Path.Hit (a : Path P) (s : Set P) := ∃ n, a.val n ∈ s
def Path.Thru (a : Path P) (p : P) := ∃ n, a.val n ≤ p
def DenseD (s : Set P) : Prop := IsLowerSet s ∧ ∀ p, ∃ q ≤ p, q ∈ s

def Path.fst (a : Path (P × Q)) : Path P :=
  ⟨fun n => (a.val n).1, fun _ _ h => (a.down h).1⟩

def Path.snd (a : Path (P × Q)) : Path Q :=
  ⟨fun n => (a.val n).2, fun _ _ h => (a.down h).2⟩

def Path.pair (a : Path P) (b : Path Q) : Path (P × Q) :=
  ⟨fun n => (a.val n, b.val n), fun _ _ h => ⟨a.down h, b.down h⟩⟩

/-- Genericity for a countable bank of dense downward closed tests. -/
def gen (P : Type u) [Preorder P] : Filter (Path P) :=
  countableGenerate {E | ∃ s : Set P, DenseD s ∧ E = {a : Path P | a.Hit s}}

instance gen_countable : CountableInterFilter (gen P) := by unfold gen; infer_instance

theorem gen_hit {s : Set P} (h : DenseD s) : ∀ᶠ a in gen P, a.Hit s :=
  CountableGenerateSets.basic ⟨s,h,rfl⟩

theorem gen_iff {f : Path P → Prop} : (∀ᶠ a in gen P, f a) ↔
    ∃ d : ℕ → Set P, (∀ i, DenseD (d i)) ∧ ∀ a : Path P, (∀ i, a.Hit (d i)) → f a := by
  constructor
  · intro h
    obtain ⟨S,hS,cS,fS⟩ := mem_countableGenerate_iff.mp h
    let T := insert (univ : Set (Path P)) S
    let : Countable T := (cS.insert _).to_subtype
    let : Nonempty T := ⟨⟨univ,mem_insert _ _⟩⟩
    have get (E : T) : ∃ s : Set P, DenseD s ∧ E.val = {a : Path P | a.Hit s} := by
      rcases mem_insert_iff.mp E.property with e|he
      · refine ⟨univ, ⟨fun _ _ _ _ => mem_univ _, fun p => ⟨p,le_rfl,mem_univ _⟩⟩, ?_⟩
        rw [e]
        symm; apply eq_univ_of_forall; exact fun a => ⟨0,mem_univ _⟩
      · exact hS he
    choose s hs es using get
    obtain ⟨t,ht⟩ := exists_surjective_nat T
    refine ⟨s ∘ t, fun i => hs (t i),fun a ha => fS (mem_sInter.mpr ?_)⟩
    intro E hE
    obtain ⟨i,hi⟩ := ht ⟨E,mem_insert_of_mem _ hE⟩
    have eq : (t i).val = E := congrArg Subtype.val hi
    rw [← eq, es]
    exact ha i
  · rintro ⟨d,hd,h⟩
    exact (eventually_countable_forall.mpr (fun i => gen_hit (hd i))).mono h

theorem gen_exists (p : P) {f : Path P → Prop} (h : ∀ᶠ a in gen P, f a) :
    ∃ a : Path P, a.Thru p ∧ f a := by
  obtain ⟨d,hd,hf⟩ := gen_iff.mp h
  choose next hn hm using fun i => (hd i).2
  let z : ℕ → P := Nat.rec p next
  let a : Path P := ⟨z,antitone_nat_of_succ_le (fun i => hn i (z i))⟩
  exact ⟨a,⟨0,le_rfl⟩,hf _ (fun i => ⟨i+1,hm i (z i)⟩)⟩

instance gen_neBot [Nonempty P] : NeBot (gen P) := by
  obtain ⟨p⟩ := ‹Nonempty P›
  refine neBot_iff.mpr fun h => ?_
  have hf : ∀ᶠ _ in gen P, False := by rw [h]; exact eventually_bot
  obtain ⟨_,_,abs⟩ := gen_exists p hf
  exact abs

theorem gen_project (π : P → Q) (hπ : Monotone π)
    (lift : ∀ p q, q ≤ π p → ∃ p' ≤ p, π p' = q)
    (F : Path P → Path Q) (e : ∀ a i, (F a).val i = π (a.val i)) :
    Tendsto F (gen P) (gen Q) := by
  apply tendsto_iff_forall_eventually_mem.mpr
  intro S hS
  obtain ⟨d,hd,good⟩ := gen_iff.mp (eventually_mem_set.mpr hS)
  refine gen_iff.mpr ⟨fun i => π ⁻¹' d i,?_,?_⟩
  · intro i
    refine ⟨fun _ _ h h' => (hd i).1 (hπ h) h',?_⟩
    intro p
    obtain ⟨q,hq,hq'⟩ := (hd i).2 (π p)
    obtain ⟨p',hp',e'⟩ := lift p q hq
    exact ⟨p',hp',show π p' ∈ d i by rw [e']; exact hq'⟩
  · intro a ha
    apply good
    intro i
    obtain ⟨n,hn⟩ := ha i
    exact ⟨n,show (F a).val n ∈ d i by rw [e]; exact hn⟩

theorem gen_fst : Tendsto (Path.fst : Path (P × Q) → Path P) (gen (P × Q)) (gen P) :=
  @gen_project (P × Q) P inferInstance inferInstance Prod.fst (fun _ _ h => h.1)
    (fun p q h => ⟨(q,p.2),⟨h,le_rfl⟩,rfl⟩) _ (fun _ _ => rfl)

theorem gen_snd : Tendsto (Path.snd : Path (P × Q) → Path Q) (gen (P × Q)) (gen Q) :=
  @gen_project (P × Q) Q inferInstance inferInstance Prod.snd (fun _ _ h => h.2)
    (fun p q h => ⟨(p.1,q),⟨le_rfl,h⟩,rfl⟩) _ (fun _ _ => rfl)

theorem gen_swap : Tendsto (fun a : Path (P × Q) => a.snd.pair a.fst)
    (gen (P × Q)) (gen (Q × P)) :=
  @gen_project (P × Q) (Q × P) inferInstance inferInstance Prod.swap (fun _ _ h => ⟨h.2,h.1⟩)
    (fun _ q h => ⟨q.swap,⟨h.2,h.1⟩,rfl⟩) _ (fun _ _ => rfl)

theorem gen_13 : Tendsto (fun a : Path ((P × Q) × R) => a.fst.fst.pair a.snd)
    (gen ((P × Q) × R)) (gen (P × R)) :=
  @gen_project ((P × Q) × R) (P × R) inferInstance inferInstance (fun p => (p.1.1,p.2)) (fun _ _ h => ⟨h.1.1,h.2⟩)
    (fun p q h => ⟨((q.1,p.1.2),q.2),⟨⟨h.1,le_rfl⟩,h.2⟩,rfl⟩) _ (fun _ _ => rfl)

theorem gen_23 : Tendsto (fun a : Path ((P × Q) × R) => a.fst.snd.pair a.snd)
    (gen ((P × Q) × R)) (gen (Q × R)) :=
  @gen_project ((P × Q) × R) (Q × R) inferInstance inferInstance (fun p => (p.1.2,p.2)) (fun _ _ h => ⟨h.1.2,h.2⟩)
    (fun p q h => ⟨((p.1.1,q.1),q.2),⟨⟨le_rfl,h.1⟩,h.2⟩,rfl⟩) _ (fun _ _ => rfl)

end
end Pins

#print axioms Pins.gen_iff
#print axioms Pins.gen_exists
#print axioms Pins.gen_project
#print axioms Pins.gen_fst
#print axioms Pins.gen_snd
#print axioms Pins.gen_swap
#print axioms Pins.gen_13
#print axioms Pins.gen_23
