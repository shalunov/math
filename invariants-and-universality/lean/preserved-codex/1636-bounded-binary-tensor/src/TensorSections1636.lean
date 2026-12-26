import IU1636Internal
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Ring.BooleanRing

/-! The module of sections on an arbitrary Boolean piece. All
elements are actual ordinal names, normalized to zero off the piece. -/
noncomputable section
namespace IU.Model1636.Hosts.Binary
open IU1645 IU1632
abbrev K := ZMod 2
abbrev W (I : Type) := I →₀ K
abbrev basis {I : Type} (i : I) : W I := Finsupp.single i 1
theorem casesK (k : K) : k = 0 ∨ k = 1 := by
  revert k
  decide

theorem span_ind {I : Type} {R : W I → Prop} (a : W I) (zero : R 0)
    (step : ∀ i b, i ∉ b.support → R b → R (basis i + b)) : R a := by
  induction a using Finsupp.induction with
  | zero => exact zero
  | single_add i k b hi hk ih =>
    obtain rfl := (casesK k).resolve_left hk
    exact step i b hi ih

structure Elementary {A : Type} [CompleteBooleanAlgebra A] (G : GroupName A lam) (p : A) : Prop where
  ab : G.abelian p
  two : ∀ q ≤ p, ∀ x, G.has q x → q ≤ (G.mul x x).agree G.unit

variable {A : Type} [CompleteBooleanAlgebra A] {p q : A} {G : GroupName A lam}
  (h : Elementary G p)
structure Section (_ : Elementary G p) where
  val : Point A
  mem : G.has p val
  off : pᶜ ≤ val.agree G.unit

namespace Section
variable {h}

theorem ext {x y : Section h} (he : p ≤ x.val.agree y.val) : x = y := by
  have eq := (IU1631.agree_eq_top_iff x.val y.val).mp (top_unique
    (Pad.split p (inf_le_right.trans he)
      (inf_le_right.trans (Test.trans x.off (rev y.off)))))
  cases x; cases y
  cases eq
  rfl

def wrap (h : Elementary G p) (x : Point A) (hx : G.has p x) : Section h :=
  ⟨Pad.cut p x G.unit,h.ab.1.ext p le_rfl _ _ hx (rev (Pad.cut_on ..)),Pad.cut_off ..⟩

instance : Zero (Section h) := ⟨⟨G.unit,h.ab.1.unit_mem,refl _ _⟩⟩
instance : Add (Section h) := ⟨fun x y => wrap h (G.mul x.val y.val)
  (h.ab.1.mul_mem p le_rfl _ _ x.mem y.mem)⟩

@[simp] theorem val_zero : (0 : Section h).val = G.unit := rfl

theorem add_at (x y : Section h) : p ≤ (x+y).val.agree (G.mul x.val y.val) := Pad.cut_on ..

theorem add_congr {x y z t : Section h} (hq : q ≤ p)
    (e : q ≤ x.val.agree y.val) (g : q ≤ z.val.agree t.val) :
    q ≤ (x+z).val.agree (y+t).val :=
  Test.trans (hq.trans (add_at x z)) (Test.trans
    (h.ab.1.mul_congr q hq _ _ _ _ (hq.trans x.mem) (hq.trans z.mem) e g)
    (rev (hq.trans (add_at y t))))

theorem two (x : Section h) : x+x = 0 := ext (Test.trans (add_at _ _) (h.two _ le_rfl _ x.mem))

instance : Neg (Section h) := ⟨id⟩

instance : AddCommGroup (Section h) where
  add_assoc x y z := by
    apply ext
    refine Test.trans (add_at _ _) (Test.trans
      (h.ab.1.mul_congr _ le_rfl _ _ _ _ (x+y).mem z.mem (add_at x y) (refl _ _)) ?_)
    exact Test.trans (h.ab.1.assoc _ le_rfl _ _ _ x.mem y.mem z.mem)
      (rev (Test.trans (add_at _ _)
        (h.ab.1.mul_congr _ le_rfl _ _ _ _ x.mem (y+z).mem (refl _ _) (add_at y z))))
  zero_add x := ext (Test.trans (add_at _ _) (h.ab.1.left _ le_rfl _ x.mem))
  add_zero x := ext (Test.trans (add_at _ _) (h.ab.1.right _ le_rfl _ x.mem))
  add_comm x y := ext (Test.trans (add_at _ _)
    (Test.trans (h.ab.2 _ le_rfl _ _ x.mem y.mem) (rev (add_at _ _))))
  neg := id
  neg_add_cancel := two
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module K (Section h) := AddCommGroup.zmodModule (n := 2) (by
  intro x; rw [two_smul]; exact two x)

def total (h : Elementary G p) (x : Point A) : Section h :=
  let b := p ⊓ G.carrier x
  wrap h (Pad.cut b x G.unit) (Pad.split b
    (h.ab.1.ext _ inf_le_left _ _ (inf_le_right.trans inf_le_right)
      (inf_le_right.trans (rev (Pad.cut_on b x G.unit))))
    (h.ab.1.ext _ inf_le_left _ _ (inf_le_left.trans h.ab.1.unit_mem)
      (inf_le_right.trans (rev (Pad.cut_off b x G.unit)))))

theorem total_at (h : Elementary G p) {x : Point A} (hq : q ≤ p) (hx : G.has q x) :
    q ≤ (total h x).val.agree x :=
  Test.trans (hq.trans (Pad.cut_on ..)) ((le_inf hq hx).trans (Pad.cut_on ..))

def gen (h : Elementary G p) (i : V) := total h (Test.atom i)

theorem gen_at {x : Point A} {i : V} (h : Elementary G p) (hq : q ≤ p) (hx : G.has q x)
    (hi : q ≤ x.piece i) : q ≤ (gen h i).val.agree x := by
  rw [← Test.atom_at] at hi
  exact Test.trans (total_at h hq (h.ab.1.ext _ hq _ _ hx hi)) (rev hi)

def sum (h : Elementary G p) := Finsupp.linearCombination K (gen h)
@[simp] theorem sum_basis (i : V) : sum h (basis i) = gen h i := by
  rw [sum,basis,Finsupp.linearCombination_single,one_smul]

end Section
end IU.Model1636.Hosts.Binary
