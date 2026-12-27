import IU13BHistory
import Mathlib.Computability.Primrec.List

/-! Internal definitions of the actual Nat.pair coding and all
primitive recursive functions. No numerical operation is added to the
membership language. -/
noncomputable section
namespace IU13B.Arith
open IUActualGroundForcing IU13B.First.Ground ZFSet
variable {s : Ground} {X : Type 1} {Γ : Env s X}

theorem pairing (s : Ground) : Binary s Nat.pair := by
  intro Y γ a b z x y t
  suffices D γ (fun w =>
      (a w < b w ∧ ∃ m, b w * b w = m ∧ m + a w = z w) ∨
      (¬a w < b w) ∧ ∃ m, a w * a w = m ∧ ∃ n, m + a w = n ∧ n + b w = z w) by
    refine this.congr fun w => ?_
    by_cases h : a w < b w <;> simp [Nat.pair,h]
  apply D.or
  · apply D.and (x.lt y)
    apply exN
    exact (times s y.n y.n (lastN _)).and (plus s (lastN _) x.n t.n)
  · apply D.and (x.lt y).not
    apply exN
    apply D.and (times s x.n x.n (lastN _))
    apply exN
    exact (plus s (lastN γ).n x.n.n (lastN _)).and (plus s (lastN _) y.n.n t.n.n)

theorem left (s : Ground) : Unary s (fun n => n.unpair.1) := by
  intro Y γ a b x y
  suffices D γ (fun w => ∃ j, Nat.pair (b w) j = a w) by
    refine this.congr fun w => ?_
    dsimp only
    constructor
    · rintro ⟨j,h⟩
      rw [← h,Nat.unpair_pair]
    · intro k
      rw [← k]; exact ⟨_,Nat.pair_unpair (a w)⟩
  apply exN
  exact pairing s y.n (lastN _) x.n

theorem right (s : Ground) : Unary s (fun n => n.unpair.2) := by
  intro Y γ a b x y
  suffices D γ (fun w => ∃ j, Nat.pair j (b w) = a w) by
    refine this.congr fun w => ?_
    dsimp only
    constructor
    · rintro ⟨j,h⟩
      rw [← h,Nat.unpair_pair]
    · intro k
      rw [← k]; exact ⟨_,Nat.pair_unpair (a w)⟩
  apply exN
  exact pairing s (lastN _) y.n x.n

theorem codeStep {g : ℕ → ℕ} (hg : Unary s g) :
    Ternary s (fun a i v => g (Nat.pair a (Nat.pair i v))) := by
  intro Y γ a i v z x j t b
  suffices D γ (fun w => ∃ u, Nat.pair (i w) (v w) = u ∧
      ∃ y, Nat.pair (a w) u = y ∧ g y = z w) by
    exact this.congr fun w => by simp
  apply exN
  apply D.and (pairing s j.n t.n (lastN _))
  apply exN
  exact (pairing s x.n.n (lastN γ).n (lastN _)).and (hg (lastN _) b.n.n)

theorem codeRec {f g : ℕ → ℕ} (hf : Unary s f) (hg : Unary s g) :
    Unary s (Nat.unpaired fun a n => n.rec (f a)
      (fun i v => g (Nat.pair a (Nat.pair i v)))) := by
  intro Y γ a b x y
  let k := fun a i v => g (Nat.pair a (Nat.pair i v))
  suffices D γ (fun w => ∃ u, (a w).unpair.1 = u ∧
      ∃ v, (a w).unpair.2 = v ∧ line f k u v = b w) by
    exact this.congr fun w => by simp [line,k]
  apply exN
  apply D.and (left s x.n (lastN _))
  apply exN
  exact (right s x.n.n (lastN _)).and
    (iteration (f := f) (g := k) hf (codeStep hg) (lastN γ).n (lastN _) y.n.n)

theorem compiled (s : Ground) {f : ℕ → ℕ} (h : Nat.Primrec f) : Unary s f := by
  induction h with
  | zero => exact fun _ y => (zero _).eq y
  | succ => exact fun x y => x.succ y
  | left => exact left s
  | right => exact right s
  | @pair f g _ _ hf hg =>
    intro Y γ a b x y
    suffices D γ (fun w => ∃ u, f (a w) = u ∧
        ∃ v, g (a w) = v ∧ Nat.pair u v = b w) by
      exact this.congr fun w => by simp
    apply exN
    apply D.and (hf x.n (lastN _))
    apply exN
    exact (hg x.n.n (lastN _)).and (pairing s (lastN γ).n (lastN _) y.n.n)
  | @comp f g _ _ hf hg =>
    intro Y γ a b x y
    suffices D γ (fun w => ∃ u, g (a w) = u ∧ f u = b w) by
      exact this.congr fun w => by simp
    apply exN
    exact (hg x.n (lastN _)).and (hf (lastN _) y.n)
  | prec _ _ hf hg => exact codeRec hf hg

theorem predicate {p : ℕ → Prop} (hp : PrimrecPred p) {x : X → ℕ} (a : N Γ x) :
    D Γ (fun w => p (x w)) := by
  classical
  let f := fun i => if p i then 0 else 1
  have k : Primrec f := Primrec.ite hp (Primrec.const _) (Primrec.const _)
  exact (compiled s (Primrec.nat_iff.mp k) a (zero Γ)).congr fun w => by simp [f]

theorem prim2 {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) (s : Ground) : Binary s f := by
  intro Y γ a b z x y t
  suffices D γ (fun w => ∃ n, Nat.pair (a w) (b w) = n ∧ Nat.unpaired f n = z w) by
    exact this.congr fun w => by simp
  apply exN
  exact (pairing s x.n y.n (lastN _)).and
    (compiled s (Primrec₂.unpaired'.mpr hf) (lastN _) t.n)

end IU13B.Arith
