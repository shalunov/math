import IU13BBase

namespace IU13B
open Set TopologicalSpace
noncomputable section

instance termDiscrete (n : ℕ) : DiscreteTopology (Term n) := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro f
  have eqn : {f} = ⋂ b : Fin (2 ^ n), {u : Term n | MapsTo u (f ⁻¹' {b}) {b}} := by
    ext u
    simp only [mem_singleton_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro rfl b x hx
      exact hx
    · intro hu
      exact ContinuousMap.ext fun x => hu (f x) (show x ∈ f ⁻¹' {f x} from rfl)
  rw [eqn]
  exact isOpen_iInter_of_finite fun b =>
    ContinuousMap.isOpen_setOfPred_mapsTo
      (isClosed_singleton.preimage f.continuous).isCompact (isOpen_discrete _)

instance termCountable (n : ℕ) : Countable (Term n) :=
  countable_of_Lindelof_of_discrete

/-- Finite binary prefixes are represented least significant bit first. -/
def pack : (n : ℕ) → C → Fin (2 ^ n)
  | 0, _ => ⟨0, by decide⟩
  | n+1, x =>
    let a := pack n (fun j => x (j+1))
    ⟨Nat.bit (x 0) a.val, by
      have ha := a.isLt
      rw [pow_succ]
      cases x 0 <;> simp only [Nat.bit_false, Nat.bit_true] <;> omega⟩

theorem pack_read (x : C) (n : ℕ) (i : ℕ) (hi : i < n) :
    bits (pack n x) i = x i := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp only [pack, bits, Nat.testBit_bit_zero]
    | succ i =>
      simp only [pack, bits, Nat.testBit_bit_succ]
      exact ih (fun j => x (j+1)) i (Nat.lt_of_succ_lt_succ hi)

theorem separate (H : Finset C) :
    ∃ d : C → (H × H → Bool), Continuous d ∧
      Function.Injective (fun x : H => d x.val) ∧
      (∀ x : H, IsClopen (d ⁻¹' {d x.val})) ∧
      ∀ x y : H, x ≠ y → Disjoint (d ⁻¹' {d x.val}) (d ⁻¹' {d y.val}) := by
  classical
  have witness (a : H × H) : ∃ i : ℕ, a.1.val i = a.2.val i → a.1 = a.2 := by
    by_cases he : a.1 = a.2
    · exact ⟨0, fun _ => he⟩
    · by_contra! hn
      exact he (Subtype.ext (funext fun i => (hn i).1))
  choose k hk using witness
  let d (x : C) (p : H × H) := x (k p)
  have hd : Continuous d := continuous_pi fun p => continuous_apply (k p)
  have hi : Function.Injective (fun x : H => d x.val) :=
    fun x y h => hk (x,y) (congrFun h (x,y))
  refine ⟨d, hd, hi, fun _ => ⟨isClosed_singleton.preimage hd,
    (isOpen_discrete _).preimage hd⟩, ?_⟩
  exact fun x y hxy => Set.disjoint_left.mpr fun _ ha hb =>
    hxy (hi ((mem_singleton_iff.mp ha).symm.trans (mem_singleton_iff.mp hb)))

theorem interpolate (n : ℕ) (H : Finset C) (F : C → C) :
    ∃ u : Term n, ∀ x ∈ H, u x = pack n (F x) := by
  classical
  obtain ⟨d, hd, hi, _⟩ := separate H
  let label (x : H) := pack n (F x.val)
  let out := Function.extend (fun x : H => d x.val) label (fun _ => pack n (fun _ => false))
  refine ⟨⟨out ∘ d, continuous_of_discreteTopology.comp hd⟩, fun x hx => ?_⟩
  exact hi.extend_apply label (fun _ => pack n (fun _ => false)) ⟨x, hx⟩

structure Stem where
  len : ℕ
  run : ∀ n : ℕ, n < len → Term n

instance : Countable Stem := by
  let code (s : Stem) : Σ l : ℕ, ∀ i : Fin l, Term i.val :=
    ⟨s.len, fun i => s.run i.val i.isLt⟩
  let decode (c : Σ l : ℕ, ∀ i : Fin l, Term i.val) : Stem :=
    ⟨c.1, fun i h => c.2 ⟨i,h⟩⟩
  exact Function.Injective.countable (f := code)
    (Function.LeftInverse.injective (g := decode) (fun s => rfl))

def Stem.pad (s : Stem) : Stream := fun n =>
  if h : n < s.len then s.run n h else ContinuousMap.const C (pack n (fun _ => false))

theorem Stem.pad_eq (s : Stem) (i : ℕ) (h : i < s.len) :
    s.pad i = s.run i h := dite_eq_left h

end
end IU13B
