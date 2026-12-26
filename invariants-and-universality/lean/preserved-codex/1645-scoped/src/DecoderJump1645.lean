import Ground1645
import WeakGround1645
import WeakUpper1645
import Test1645
import Pack1645
import CohenCode1645

/-! The unconditional decoder part of §16.4.5 (3720–3735). -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal IU1631 IU1632 IU.Root.Packing
universe u
variable {a κ μ : Cardinal.{u}} {n : ℕ}

abbrev axes (n : ℕ) := Axis.{u} (n+2)
abbrev fixed (n : ℕ) (a : Cardinal.{u}) := table (fun _ : axes.{u} n => Color a)
abbrev bitProblem (n : ℕ) (a κ : Cardinal.{u}) := bits (CohenBA κ) (axes.{u} n) a κ
abbrev weakProblem (n : ℕ) (a κ : Cardinal.{u}) := weak (CohenBA κ) (axes.{u} n) a κ

def spectrum (a κ : Cardinal.{u}) := if a ≤ ℵ₁ then 1 else Order.succ κ

theorem spectrum_small (h : a ≤ ℵ₁) : spectrum a κ = 1 := ite_eq_left h

theorem spectrum_large (h : ℵ_ 2 ≤ a) : spectrum a κ = Order.succ κ :=
  ite_eq_right (not_le.mpr ((aleph_lt_aleph.mpr (one_lt_two : (1 : Ordinal.{u}) < 2)).trans_le h))

theorem separatedRows (κ : Cardinal.{u}) :
    Separated (fun i : Color κ => cohenCode (Test.atom i)) := by
  classical
  intro p hp i j h
  have hi := (cohenCode_iff p (Test.atom i) (Test.atom j)).mpr h
  rw [Test.atom_at] at hi
  by_contra ne
  exact hp.not_ge (hi.trans (show (Test.atom (B := CohenBA κ) i).piece j ≤ ⊥
    from by simp [Test.atom,Ne.symm ne]))

structure Decoders (a κ : Cardinal.{u}) (n : ℕ) (μ : Cardinal.{u}) : Prop where
  groundBits : ArrayNumber (n+2) a κ Bitslot.{u} = 1
  groundWeak : WeakArrayNumber (n+2) a κ = 1
  groundFixed : (fixed n a).v κ = ↑μ
  invariant : ∀ p : CohenBA κ, ⊥ < p →
    (fixed n a).extensionNumber κ p = ↑μ ∧ (fixed n a).familyNumber κ p = ↑μ
  least : (fixed n a).leastTruth (CohenBA κ) κ μ = ⊤
  bitExact : (bitProblem n a κ).Exact μ
  weakExact : (weakProblem n a κ).Exact μ
  weakCover : ∀ p, (weakProblem n a κ).Cover μ.ord p
  bitCover : ∀ p, (bitProblem n a κ).Cover μ.ord p

/-- These two local constructions suffice for the same list minimum. -/
theorem Decoders.transport (d : Decoders a κ n μ) (P : Problem (CohenBA κ))
    (up : (weakProblem n a κ).Coding P) (down : P.Coding (bitProblem n a κ)) :
    P.Exact μ :=
  Problem.ofBounds (fun p => up.cover (d.weakCover p))
    (fun τ ht p hp h => d.bitExact.shorter τ ht p hp (down.cover h))

theorem decoderJump (h : Arithmetic κ) (c : CohenFacts κ) (n : ℕ)
    (ha : ℵ₀ ≤ a) (hak : a ≤ κ) : Decoders a κ n (spectrum a κ) := by
  have v : (fixed n a).v κ = ↑(spectrum a κ) := groundFixed h n ha hak
  obtain ⟨hg,hmin⟩ := IU1631.System.v_spec v
  have tr := c.transfer.systems (fixed n a)
  have upper (p : CohenBA κ) : (weakProblem n a κ).Cover (spectrum a κ).ord p :=
    weakUpper h.infinite hak c.transfer.count ((table_iff _).mp hg) p
  have test : (weakProblem n a κ).Coding (bitProblem n a κ) :=
    testCoding ha h.infinite
  have upperBit (p) := test.cover (upper p)
  have lower (τ) (hlt : τ < (spectrum a κ).ord) (p : CohenBA κ) (hp : ⊥ < p) :
      ¬ (bitProblem n a κ).Cover τ p := by
    intro hc
    apply hmin τ hlt
    apply (table_iff _).mpr
    exact countablePacking (r := n+2) ⟨0, by omega⟩ ha h.infinite c.transfer.size
      c.transfer.count h.countable _ (separatedRows κ) hp hc
  have wg := weakGround h.strong h.infinite ha hak (n+2) (by omega)
  refine ⟨wg.1,wg.2,v,?_,(tr.attained _ v).2.2.1, Problem.ofBounds upperBit lower,
    Problem.ofBounds upper (fun τ ht p hp hw => lower τ ht p hp (test.cover hw)),
    upper,upperBit⟩
  intro p hp
  exact ⟨(tr.equality p hp).1.trans v,(tr.equality p hp).2.trans v⟩

end IU1645
end
#print axioms IU1645.decoderJump
#print axioms IU1645.Decoders.transport
