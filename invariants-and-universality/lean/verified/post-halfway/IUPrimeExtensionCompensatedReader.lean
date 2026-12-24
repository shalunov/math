import IUPrimeExtensionAnalyticEnvelope

open Set Function MeasureTheory
open scoped Classical BigOperators
namespace InvariantsUniversality.PrimeExtension

abbrev PrimeAddress := Σ n : ℕ, (Fin n → Bool) × (Fin (n+1) → ℕ)
abbrev PrimeDelay := ℕ → ℕ

def delayAddress (z : PrimeAddress) (s : PrimeDelay) : PrimeAddress :=
  ⟨z.1,z.2.1,fun i => z.2.2 i + s i⟩

@[simp] theorem delayAddress_zero (z : PrimeAddress) :
    delayAddress z (fun _ => 0) = z := by
  rcases z with ⟨n,u,b⟩
  simp [delayAddress]

theorem delayAddress_add (z : PrimeAddress) (s t : PrimeDelay) :
    delayAddress (delayAddress z s) t = delayAddress z (s+t) := by
  rcases z with ⟨n,u,b⟩
  simp only [delayAddress,Pi.add_apply,Nat.add_assoc]

/-- Abstract finite-budget interface. A concrete instance will be obtained
from closed witnesses and finite path concatenation, not assumed. -/
structure CompensatedReader (E : Cantor → Cantor → Prop) where
  read : Cantor → Bits PrimeAddress
  cont : Continuous read
  mono : ∀ x z (s t : PrimeDelay), (∀ i,s i ≤ t i) →
    read x (delayAddress z s) = true → read x (delayAddress z t) = true
  forward : ∀ x y,E x y → ∃ s : PrimeDelay, ∀ z,
    (read x z = true ∨ read y z = true) →
    read x (delayAddress z s) = true ∧ read y (delayAddress z s) = true
  backward : ∀ x y, (∃ s : PrimeDelay,∀ z,
    (read x z = true ∨ read y z = true) →
    read x (delayAddress z s) = true ∧ read y (delayAddress z s) = true) → E x y

namespace CompensatedReader

variable {E : Cantor → Cantor → Prop} (R : CompensatedReader E)

theorem read_survives (x : Cantor) (z : PrimeAddress) (s : PrimeDelay)
    (h : R.read x z = true) : R.read x (delayAddress z s) = true :=
  R.mono x z (fun _=>0) s (fun _=>Nat.zero_le _) (by simpa only [delayAddress_zero] using h)

def bankCovered (A : Set PrimeAddress) : Prop :=
  ∃ n : ℕ,∃ x y : Fin n → Cantor, (∀ i,E (x i) (y i)) ∧
    ∀ z∈A,∃ i,R.read (x i) z ≠ R.read (y i) z

def generated : BitIdeal PrimeAddress where
  sets := {A | R.bankCovered A}
  empty_mem := ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun z hz => by cases hz⟩
  mono_mem := fun h ⟨n,x,y,he,ht⟩ => ⟨n,x,y,he,fun z hz => ht z (h hz)⟩
  union_mem := by
    rintro A B ⟨n,x,y,he,ha⟩ ⟨m,p,q,hf,hb⟩
    refine ⟨n+m,Fin.addCases x p,Fin.addCases y q,?_,?_⟩
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [Fin.addCases_left] using he j
      · simpa only [Fin.addCases_right] using hf j
    · intro z hz
      cases hz with
      | inl h =>
        obtain ⟨i,hi⟩ := ha z h
        exact ⟨Fin.castAdd m i,by simpa only [Fin.addCases_left] using hi⟩
      | inr h =>
        obtain ⟨i,hi⟩ := hb z h
        exact ⟨Fin.natAdd n i,by simpa only [Fin.addCases_right] using hi⟩

theorem related_mem_generated {x y : Cantor} (h : E x y) :
    bitsDiff (R.read x) (R.read y) ∈ R.generated.sets :=
  ⟨1,fun _=>x,fun _=>y,fun _=>h,fun _ hz=>⟨0,hz⟩⟩

theorem delay_of_covered_diff {x y : Cantor} (h : R.bankCovered (bitsDiff (R.read x) (R.read y))) :
    ∃ s : PrimeDelay,∀ z,
      (R.read x z = true ∨ R.read y z = true) →
      R.read x (delayAddress z s) = true ∧ R.read y (delayAddress z s) = true := by
  obtain ⟨n,p,q,he,hcover⟩ := h
  choose s hs using (fun i => R.forward (p i) (q i) (he i))
  let b : PrimeDelay := fun j => Finset.univ.sup (fun i : Fin n => s i j)
  have hsb (i : Fin n) (j : ℕ) : s i j ≤ b j :=
    Finset.le_sup (f := fun i : Fin n => s i j) (Finset.mem_univ i)
  let amt (k : ℕ) : PrimeDelay := fun j => k*b j
  refine ⟨amt n,?_⟩
  intro z hstart
  have active (k : ℕ) :
      R.read x (delayAddress z (amt k)) = true ∨ R.read y (delayAddress z (amt k)) = true :=
    hstart.imp (R.read_survives x z (amt k)) (R.read_survives y z (amt k))
  by_contra hn
  have stays (k : Fin (n+1)) :
      R.read x (delayAddress z (amt k.val)) ≠ R.read y (delayAddress z (amt k.val)) := by
    intro hEq
    have hLe (j : ℕ) : amt k.val j ≤ amt n j :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt_succ k.isLt)
    have xon : R.read x (delayAddress z (amt k.val)) = true :=
      (active k).elim id (fun h => hEq.trans h)
    exact hn ⟨R.mono x z _ _ hLe xon,R.mono y z _ _ hLe (hEq.symm.trans xon)⟩
  choose pick hp using fun k => hcover (delayAddress z (amt (k : Fin (n+1)).val)) (stays k)
  have notsame {k l : Fin (n+1)} (lt : k < l) (eq : pick k = pick l) : False := by
    let v := pick k
    have old : R.read (p v) (delayAddress z (amt k.val)) = true ∨
        R.read (q v) (delayAddress z (amt k.val)) = true := by
      have bad := hp k
      cases h₁ : R.read (p v) (delayAddress z (amt k.val)) <;>
        cases h₂ : R.read (q v) (delayAddress z (amt k.val)) <;>
        simp_all [v]
    obtain ⟨h₁,h₂⟩ := hs v (delayAddress z (amt k.val)) old
    rw [delayAddress_add] at h₁ h₂
    have bound (j : ℕ) : (amt k.val+s v) j ≤ amt l.val j := by
      change k.val*b j+s v j≤l.val*b j
      have hh := Nat.mul_le_mul_right (b j) (show k.val+1≤l.val from lt)
      rw [Nat.add_mul,one_mul] at hh
      exact (Nat.add_le_add_left (hsb v j) _).trans hh
    have a := R.mono (p v) z _ _ bound h₁
    have d := R.mono (q v) z _ _ bound h₂
    have f : pick l = v := eq.symm
    apply hp l
    rw [f]
    exact a.trans d.symm
  have inj : Injective pick := by
    intro k l eq
    rcases lt_trichotomy k l with h|h|h
    · exact (notsame h eq).elim
    · exact h
    · exact (notsame h eq.symm).elim
  have impossible := Fintype.card_le_of_injective pick inj
  simp only [Fintype.card_fin,Nat.not_succ_le_self] at impossible

theorem mem_generated_related {x y : Cantor}
    (h : bitsDiff (R.read x) (R.read y) ∈ R.generated.sets) : E x y :=
  R.backward x y (R.delay_of_covered_diff h)

end CompensatedReader
end InvariantsUniversality.PrimeExtension
