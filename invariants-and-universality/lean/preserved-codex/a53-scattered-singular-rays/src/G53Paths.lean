import BorelProof.Exhaustion
import G53Group

/-!
The Borel relation of all permitted finite paths. We first keep the
word product so that an arbitrary action, including a nonfree one,
may later identify different products at the same endpoint.
-/

noncomputable section
open Weiss
namespace G53
universe u
variable {X : Type u} [MulAction Γ X]

inductive Path (R : Γ → X → Prop) (x : X) : Γ → Prop
  | nil : Path R x 1
  | add {g s : Γ} : Path R x g → R s (g • x) → Path R x (s*g)

namespace Path

variable {R : Γ → X → Prop} {x : X} {g h : Γ}

theorem single (r : R g x) : Path R x g := by
  have p : R g ((1 : Γ) • x) := by rwa [one_smul]
  simpa only [mul_one] using (Path.add Path.nil p)

theorem join (p : Path R x g) (q : Path R (g • x) h) : Path R x (h*g) := by
  induction q with
  | nil => rwa [one_mul]
  | @add t s _ e ih =>
    rw [mul_assoc]
    exact ih.add (by rwa [mul_smul])

theorem reverse (r : ∀ t y, R t y → R t⁻¹ (t • y)) (p : Path R x g) :
    Path R (g • x) g⁻¹ := by
  induction p with
  | nil => rw [inv_one]; exact .nil
  | @add t s _ e ih =>
    rw [mul_inv_rev,mul_smul]
    exact (single (r _ _ e)).join (by rwa [inv_smul_smul])

/-- A test at an exact finite length using countably many possible
values of the previous and last products. -/
def lengthTest (R : Γ → X → Prop) : ℕ → Γ → X → Prop :=
  Nat.rec (motive:=fun _ => Γ → X → Prop) (fun g _ => g = 1)
    (fun _ prev g x => ∃ t s : Γ, g = s*t ∧ prev t x ∧ R s (t • x))

theorem length_iff : Path R x g ↔ ∃ k, lengthTest R k g x := by
  constructor
  · intro p
    induction p with
    | nil => exact ⟨0,rfl⟩
    | add _ e ih =>
      obtain ⟨k,hk⟩ := ih
      exact ⟨k+1,_,_,rfl,hk,e⟩
  · rintro ⟨k,hk⟩
    induction k generalizing g with
    | zero =>
      change g = 1 at hk
      rw [hk]
      exact .nil
    | succ k ih =>
      change ∃ t s : Γ, g = s*t ∧ lengthTest R k t x ∧ R s (t • x) at hk
      obtain ⟨t,s,rfl,p,q⟩ := hk
      exact .add (ih p) q

def Related (R : Γ → X → Prop) (x y : X) := ∃ g : Γ, Path R x g ∧ g • x = y

theorem equiv (r : ∀ t y, R t y → R t⁻¹ (t • y)) : Equivalence (Related R) := by
  refine ⟨fun x => ⟨1,.nil,one_smul Γ x⟩,?_,?_⟩
  · rintro x _ ⟨g,p,rfl⟩
    exact ⟨_,reverse r p,inv_smul_smul _ _⟩
  · rintro x _ _ ⟨g,p,rfl⟩ ⟨h,q,rfl⟩
    exact ⟨_,p.join q,mul_smul h g x⟩

variable [MeasurableSpace X]

theorem measurable (act : BorelAction Γ X) (mb : ∀ s, Borel (R s)) (g : Γ) :
    Borel (fun x => Path R x g) := by
  have m (k : ℕ) (t : Γ) : Borel (lengthTest R k t) := by
    induction k generalizing t with
    | zero => exact borel_const _
    | succ k ih =>
      change Borel (fun x => ∃ u s : Γ, t = s*u ∧ lengthTest R k u x ∧ R s (u • x))
      exact borel_ex fun u => borel_ex fun s =>
        (borel_const _).and ((ih u).and ((mb s).comp (act u)))
  exact (borel_ex fun k => m k g).congr (fun _ => length_iff.symm)

theorem finiteBorel [StandardBorelSpace X] (act : BorelAction Γ X)
    (mb : ∀ s, Borel (R s)) (r : ∀ t y, R t y → R t⁻¹ (t • y))
    (fin : ∀ x, ((fun g : Γ => g • x) '' {g | Path R x g}).Finite) :
    FiniteBorel (Related R) := by
  refine ⟨equiv r,?_,fun x => fin x⟩
  exact borel_ex fun g => ((measurable act mb g).comp measurable_fst).and
    (borel_equal.pull ((act g).comp measurable_fst) measurable_snd)

end Path

/-- Products along a fixed word are eventually permitted, by taking
the maximum of finitely many thresholds along the orbit. -/
theorem path_capture (R : ℕ → Γ → X → Prop)
    (capture : ∀ s : Γ, (s = a ∨ s = b ∨ s = c ∨ s = d) → ∀ x, ∃ m, ∀ n ≥ m, R n s x)
    (x : X) (g : Γ) : ∃ m, ∀ n ≥ m, Path (R n) x g := by
  refine generated (P:=fun h => ∃ m, ∀ n ≥ m, Path (R n) x h) ⟨0,fun _ _ => .nil⟩ ?_ g
  rintro s hs t ⟨m,p⟩
  obtain ⟨k,e⟩ := capture s hs (t • x)
  exact ⟨max m k,fun n hn => (p n ((le_max_left m k).trans hn)).add
    (e n ((le_max_right m k).trans hn))⟩

variable [MeasurableSpace X] [StandardBorelSpace X]

/-- Finite classes are tested on the actual endpoint sets. The
permitted products themselves may form an infinite subset of Γ. -/
theorem path_exhaustion (act : Weiss.BorelAction Γ X) (R : ℕ → Γ → X → Prop)
    (mb : ∀ n s, Weiss.Borel (R n s))
    (symm : ∀ n s x, R n s x → R n s⁻¹ (s • x))
    (fin : ∀ n x, ((fun g : Γ => g • x) '' {g | Path (R n) x g}).Finite)
    (capture : ∀ s : Γ, (s = a ∨ s = b ∨ s = c ∨ s = d) → ∀ x, ∃ m, ∀ n ≥ m, R n s x) :
    Weiss.Hyperfinite (Weiss.Orbit Γ : X → X → Prop) := by
  refine Hyperfinite.of_eventual (fun n => Path.Related (R n))
    (fun n => Path.finiteBorel act (mb n) (symm n) (fin n)) ?_ ?_
  · rintro _ x y ⟨g,_,e⟩
    exact ⟨g,e⟩
  · rintro x _ ⟨g,rfl⟩
    obtain ⟨m,p⟩ := path_capture R capture x g
    exact ⟨m,fun n hn => ⟨g,p n hn,rfl⟩⟩

end G53
