import IU1636Mixed
import Mathlib.GroupTheory.Exponent

/-! Integer-linear calculations on the actual named group. The
restriction to a Boolean piece is a projection endomorphism. -/
noncomputable section
namespace IU.Model1636.Integral
open Cardinal IU1631 IU1632 IU1645
abbrev V := Color lam
abbrev Pt (A : Type) [CompleteBooleanAlgebra A] := Val A lam

variable {A : Type} [CompleteBooleanAlgebra A] {p q : A}
  {G : GroupName A lam} (h : G.abelian ⊤)

structure Sec (_ : G.abelian ⊤) where
  val : Pt A
  mem : G.has ⊤ val

structure Action (A M : Type) [CompleteBooleanAlgebra A] [AddCommGroup M] where
  cut : A → M →+ M
  down : ∀ {p q}, p ≤ q → ∀ x, cut p (cut q x) = cut p x

namespace Sec
variable {h}
@[ext] theorem ext {x y : Sec h} (he : x.val = y.val) : x = y := by
  cases x; cases y; cases he; rfl

instance : Zero (Sec h) := ⟨⟨G.unit,h.1.unit_mem⟩⟩
instance : Add (Sec h) := ⟨fun x y => ⟨G.mul x.val y.val,h.1.mul_mem ⊤ le_rfl _ _ x.mem y.mem⟩⟩
instance : Neg (Sec h) := ⟨fun x => ⟨G.inv x.val,h.1.inv_mem ⊤ le_rfl _ x.mem⟩⟩

theorem same {x y : Sec h} (he : ⊤ ≤ x.val.agree y.val) : x = y :=
  ext ((agree_eq_top_iff _ _).mp (top_unique he))

instance : AddCommGroup (Sec h) where
  zero_add x := same (h.1.left ⊤ le_rfl _ x.mem)
  add_zero x := same (h.1.right ⊤ le_rfl _ x.mem)
  add_assoc x y z := same (h.1.assoc ⊤ le_rfl _ _ _ x.mem y.mem z.mem)
  add_comm x y := same (h.2 ⊤ le_rfl _ _ x.mem y.mem)
  neg_add_cancel x := same (h.1.inverse ⊤ le_rfl _ x.mem)
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem rev {x y : Pt A} (he : p ≤ x.agree y) : p ≤ y.agree x :=
  he.trans_eq (Index.agree_symm _ _)

def part (p : A) (x : Sec h) : Sec h :=
  ⟨Pad.cut p x.val G.unit, Pad.split p
    (h.1.ext _ le_top _ _ (le_top.trans x.mem) (rev (inf_le_right.trans (Pad.cut_on ..))))
    (h.1.ext _ le_top _ _ (le_top.trans h.1.unit_mem) (rev (inf_le_right.trans (Pad.cut_off ..))))⟩

theorem on (p : A) (x : Sec h) : p ≤ (part p x).val.agree x.val := Pad.cut_on ..
theorem off (p : A) (x : Sec h) : pᶜ ≤ (part p x).val.agree (0 : Sec h).val := Pad.cut_off ..

theorem part_eq {x y : Sec h} : part p x = y ↔ p ≤ y.val.agree x.val ∧ pᶜ ≤ y.val.agree G.unit := by
  refine ⟨fun e => e ▸ (show p ≤ (part p x).val.agree x.val ∧
    pᶜ ≤ (part p x).val.agree G.unit from ⟨on p x,off p x⟩),?_⟩
  rintro ⟨a,b⟩
  exact same (Pad.split p (inf_le_right.trans (Test.trans (on p x) (rev a)))
    (inf_le_right.trans (Test.trans (off p x) (rev b))))

theorem add_at {x y z t : Sec h} (hx : p ≤ x.val.agree z.val) (hy : p ≤ y.val.agree t.val) :
    p ≤ (x+y).val.agree (z+t).val :=
  h.1.mul_congr p le_top _ _ _ _ (le_top.trans x.mem) (le_top.trans y.mem) hx hy

def restrict (p : A) : Sec h →+ Sec h where
  toFun := part p
  map_zero' := part_eq.mpr ⟨le_top.trans (Index.agree_self _).ge,le_top.trans (Index.agree_self _).ge⟩
  map_add' x y := by
    refine part_eq.mpr ⟨add_at (on p x) (on p y),?_⟩
    have he := add_at (off p x) (off p y)
    rw [zero_add] at he
    exact he

theorem restrict_iff {x y : Sec h} :
    restrict p x = restrict p y ↔ p ≤ x.val.agree y.val := by
  change part p x = part p y ↔ _
  rw [part_eq]
  exact ⟨fun e => Test.trans (rev e.1) (on p y),fun e => ⟨Test.trans (on p y) (rev e),off p y⟩⟩

def action (h : G.abelian ⊤) : Action A (Sec h) :=
  ⟨restrict,fun {_ _} hp x => restrict_iff.mpr (hp.trans (on _ x))⟩

def gen (h : G.abelian ⊤) (i : V) : Sec h := ⟨G.clipped i,G.clipped_mem h.1 i⟩

theorem locate (x : Sec h) (hp : ⊥ < p) :
    ∃ q : A, ⊥ < q ∧ q ≤ p ∧ ∃ i, restrict q x = restrict q (gen h i) := by
  obtain ⟨q,hq,hqp,i,hi⟩ := Hosts.pick hp (le_top.trans x.val.total.ge)
  exact ⟨q,hq,hqp,i,restrict_iff.mpr (G.clipped_eq h.1 (le_top.trans x.mem) hi)⟩

end Sec
end IU.Model1636.Integral
