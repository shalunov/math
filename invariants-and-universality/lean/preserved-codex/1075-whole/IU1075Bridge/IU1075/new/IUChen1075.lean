import JPCube
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Ring

/-! A continuous family of distinct normal subgroups of the two-generator free group.
A move shifts the cursor. A write adds a translate of the parameter to the tape
and accumulates the old value at the cursor. Two writes at distance n+1
commute exactly when bit n vanishes. -/
namespace IU1075.Bank
open InvariantsUniversality.JPCube (Cantor)
open Set
abbrev F₂ := FreeGroup Bool
abbrev State := ℤ × (ℤ → ℤ) × ℤ

def wt (r : Cantor) (z : ℤ) : ℤ :=
  if 0 < z then (r (z.toNat - 1)).toNat else 0

def step (k : ℤ) : Equiv.Perm State where
  toFun x := (x.1 + k, x.2)
  invFun x := (x.1 - k, x.2)
  left_inv x := by simp
  right_inv x := by simp

def write (r : Cantor) (k : ℤ) (x : State) : State :=
  (x.1, fun i => x.2.1 i + k * wt r (i - x.1), x.2.2 + k * x.2.1 x.1)

theorem undo (r : Cantor) (k : ℤ) (x : State) :
    write r (-k) (write r k x) = x := by
  rcases x with ⟨p,f,c⟩
  simp [write, show wt r 0 = 0 by simp [wt]]

def lamp (r : Cantor) : Equiv.Perm State where
  toFun := write r 1
  invFun := write r (-1)
  left_inv := undo r 1
  right_inv x := by simpa only [neg_neg] using undo r (-1) x

def rep (r : Cantor) : F₂ →* Equiv.Perm State :=
  FreeGroup.lift (fun b => if b then step 1 else lamp r)

def bank (r : Cantor) := (rep r).ker
instance (r : Cantor) : (bank r).Normal := by unfold bank; infer_instance

def LocalRead {Y : Type} (f : Cantor → Y) : Prop :=
  ∃ k : ℕ, ∀ r s : Cantor, (∀ i < k, r i = s i) → f r = f s

theorem read_wt (z : ℤ) : LocalRead (fun r => wt r z) := by
  refine ⟨z.toNat + 1, fun r s h => ?_⟩
  simp only [wt, h (z.toNat - 1) (by omega)]

def Form (g : F₂) : Prop :=
  ∃ (d : ℤ) (L : (ℤ → ℤ) → ℤ) (C : Cantor → ℤ),
    L (fun _ => 0) = 0 ∧ (∀ j, LocalRead (fun r => L (fun i => wt r (j - i)))) ∧
    LocalRead C ∧ ∀ r p f c, rep r g (p,f,c) =
      (p+d, fun j => f j + L (fun i => wt r (j - (p+i))),
       c + L (fun i => f (p+i)) + C r)

theorem form_one : Form 1 := by
  exact ⟨0, fun _ => 0, fun _ => 0, rfl, fun _ => ⟨0, fun _ _ _ => rfl⟩,
    ⟨0, fun _ _ _ => rfl⟩, fun r p f c => by simp⟩

theorem form_step {a g : F₂} (k : ℤ) (ha : ∀ r, rep r a = step k) (hg : Form g) :
    Form (a * g) := by
  obtain ⟨d,L,C,h0,hL,hC,h⟩ := hg
  refine ⟨d+k,L,C,h0,hL,hC,fun r p f c => ?_⟩
  rw [map_mul, Equiv.Perm.mul_apply, ha, h]
  simp [step, add_assoc]

theorem form_write {a g : F₂} (k : ℤ) (ha : ∀ r x, rep r a x = write r k x)
    (hg : Form g) : Form (a * g) := by
  obtain ⟨d,L,C,h0,hL,hC,h⟩ := hg
  refine ⟨d, fun f => L f + k * f d, fun r => C r + k * L (fun i => wt r (d - i)),
    by simp [h0], ?_, ?_, ?_⟩
  · intro j
    obtain ⟨u,hu⟩ := hL j
    obtain ⟨v,hv⟩ := read_wt (j-d)
    refine ⟨u+v,fun r s he => ?_⟩
    exact congrArg₂ (· + ·) (hu r s (fun i hi => he i (by omega)))
      (congrArg (k * ·) (hv r s (fun i hi => he i (by omega))))
  · obtain ⟨u,hu⟩ := hC
    obtain ⟨v,hv⟩ := hL d
    refine ⟨u+v,fun r s he => ?_⟩
    exact congrArg₂ (· + ·) (hu r s (fun i hi => he i (by omega)))
      (congrArg (k * ·) (hv r s (fun i hi => he i (by omega))))
  · intro r p f c
    rw [map_mul, Equiv.Perm.mul_apply, ha, h]
    simp only [write, add_sub_add_left_eq_sub, Prod.mk.injEq, true_and]
    exact ⟨funext fun _ => by ring, by ring⟩

theorem form_all (a : F₂) : Form a := by
  suffices ∀ g, Form g → Form (a * g) by simpa using this 1 form_one
  induction a using FreeGroup.induction_on with
  | one => simp
  | of b =>
    cases b
    · exact fun _ h => form_write 1 (fun r x => by simp [rep]; rfl) h
    · exact fun _ h => form_step 1 (fun r => by simp [rep]) h
  | inv_of b _ =>
    cases b
    · exact fun _ h => form_write (-1) (fun r x => by simp [rep]; rfl) h
    · exact fun _ h => form_step (-1) (fun r => by
        rw [map_inv]; simp only [rep, FreeGroup.lift_apply_of, ↓reduceIte]
        ext x <;> simp [step, sub_eq_add_neg]) h
  | mul a b ha hb =>
    intro g h
    rw [mul_assoc]
    exact ha _ (hb _ h)

theorem local_mem (a : F₂) : LocalRead (fun r => a ∈ bank r) := by
  obtain ⟨d,L,C,h0,_,⟨k,hk⟩,h⟩ := form_all a
  refine ⟨k,fun r s he => ?_⟩
  have imp (x y : Cantor) (heq : C x = C y) (hx : a ∈ bank x) : a ∈ bank y := by
    have id : rep x a = 1 := hx
    have base (f : ℤ → ℤ) := h x 0 f 0
    have hz := base (fun _ => 0)
    simp only [id, Equiv.Perm.one_apply, zero_add, Prod.mk.injEq, h0] at hz
    have vanish (f : ℤ → ℤ) : L f = 0 := by
      have u := base f
      simp only [id, Equiv.Perm.one_apply, zero_add, Prod.mk.injEq, ← hz.2.2, add_zero] at u
      exact u.2.2.symm
    change rep y a = 1
    apply Equiv.ext
    rintro ⟨p,f,c⟩
    rw [h]
    simp only [← hz.1, ← heq, ← hz.2.2, vanish, add_zero, Equiv.Perm.one_apply]
  exact propext ⟨imp r s (hk r s he), imp s r (hk r s he).symm⟩

def atWord (n : ℕ) : F₂ :=
  (FreeGroup.of true ^ n)⁻¹ * FreeGroup.of false * FreeGroup.of true ^ n

theorem steps (r : Cantor) (n : ℕ) :
    rep r (FreeGroup.of true ^ n) = step n := by
  induction n with
  | zero => ext x <;> simp [step]
  | succ n ih =>
    rw [pow_succ, map_mul, ih, show rep r (FreeGroup.of true) = step 1 by simp [rep]]
    ext x <;> simp [step]
    ring

theorem read_at (r : Cantor) (n : ℕ) (p : ℤ) (f : ℤ → ℤ) (c : ℤ) :
    rep r (atWord n) (p,f,c) =
      (p, fun i => f i + wt r (i - (p+n)), c + f (p+n)) := by
  rw [atWord, map_mul, map_mul, map_inv, steps,
    show rep r (FreeGroup.of false) = lamp r by simp [rep]]
  simp [step, lamp, write]

def probe (n : ℕ) : F₂ :=
  (atWord 0 * atWord (n+1)) * (atWord (n+1) * atWord 0)⁻¹

theorem probe_bit (r : Cantor) (n : ℕ) : probe n ∈ bank r ↔ r n = false := by
  have lo (p : ℤ) : wt r (p - (p + ((n+1 : ℕ) : ℤ))) = 0 := by
    rw [wt, ite_eq_right (by omega)]
  have hi (p : ℤ) : wt r (p + ((n+1 : ℕ) : ℤ) - p) = (r n).toNat := by
    rw [wt, ite_eq_left (by omega)]
    rw [show (p + ((n+1 : ℕ) : ℤ) - p).toNat - 1 = n by omega]
  change rep r (probe n) = 1 ↔ _
  rw [probe, map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul]
  constructor
  · intro h
    have e := congrArg (fun a : Equiv.Perm State => (a (0,fun _ => 0,0)).2.2) h
    simp only [Equiv.Perm.mul_apply, read_at, Nat.cast_zero, add_zero, lo, hi] at e
    cases he : r n with
    | false => rfl
    | true => rw [he] at e; norm_num at e
  · intro h
    apply Equiv.ext
    rintro ⟨p,f,c⟩
    simp only [Equiv.Perm.mul_apply, read_at, Nat.cast_zero, add_zero, lo, hi, h,
      Bool.toNat_false, Prod.mk.injEq, true_and]
    exact ⟨funext fun _ => by ring, by ring⟩

theorem bank_injective : Function.Injective bank := by
  intro r s h
  funext n
  have e : r n = false ↔ s n = false := by rw [← probe_bit, ← probe_bit, h]
  cases hr : r n <;> cases hs : s n <;> simp [hr, hs] at e ⊢

theorem local_clopen {p : Cantor → Prop} (h : LocalRead p) : IsClopen {x | p x} := by
  obtain ⟨k,hk⟩ := h
  have op (q : Cantor → Prop) (hq : ∀ r s : Cantor, (∀ i < k, r i = s i) → q r = q s) :
      IsOpen {x | q x} := by
    apply isOpen_iff_forall_mem_open.mpr
    intro r hr
    refine ⟨PiNat.cylinder r k, ?_, PiNat.isOpen_cylinder _ _ _, PiNat.self_mem_cylinder _ _⟩
    intro s hs
    exact Eq.mpr (hq s r hs) hr
  exact ⟨isOpen_compl_iff.mp (op (fun x => ¬p x) (fun r s e => congrArg Not (hk r s e))),
    op p hk⟩

theorem bank_clopen (a : F₂) : IsClopen {r | a ∈ bank r} := local_clopen (local_mem a)

instance : Countable F₂ := by
  have h : Function.Surjective (FreeGroup.mk (α := Bool)) :=
    fun x => Quot.inductionOn x fun l => ⟨l,rfl⟩
  exact h.countable

theorem quotient_count (r : Cantor) : Countable (F₂ ⧸ bank r) :=
  (QuotientGroup.mk'_surjective (bank r)).countable

theorem countable_exception (D : Type) [Group D] [Countable D] :
    {r : Cantor | ∃ φ : (F₂ ⧸ bank r) →* D, Function.Injective φ}.Countable := by
  apply (countable_range fun m : Bool → D => (FreeGroup.lift m).ker).preimage bank_injective |>.mono
  rintro r ⟨φ,hφ⟩
  let g := φ.comp (QuotientGroup.mk' (bank r))
  refine ⟨fun b => g (FreeGroup.of b), ?_⟩
  have e : FreeGroup.lift (fun b => g (FreeGroup.of b)) = g :=
    FreeGroup.ext_hom _ _ fun _ => FreeGroup.lift_apply_of
  dsimp only
  rw [e]
  ext x
  change φ (QuotientGroup.mk' (bank r) x) = 1 ↔ x ∈ bank r
  rw [← map_one φ, hφ.eq_iff]
  exact QuotientGroup.eq_one_iff _

end IU1075.Bank
