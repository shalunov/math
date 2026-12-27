import IntegralLinear1636

/-! Bilinear extension on the common group. A decoded entry is cut
to zero precisely off the event where both orders annihilate it. -/
noncomputable section
namespace IU.Model1636.Integral
open IU1632 IU1645
open scoped Classical
variable {A M : Type} [CompleteBooleanAlgebra A] [AddCommGroup M] {p : A} {S : Space A M}

structure Cells (S : Space A M) where
  value : Cell → Cell → M
  left : ∀ j, Killed S (fun i => value i j)
  right : ∀ i, Killed S (value i)

namespace Cells

def valid (S : Space A M) (x : M) (i j : Cell) :=
  S.eq ((ord i.1 : ℤ) • x) 0 ⊓ S.eq ((ord j.1 : ℤ) • x) 0

def clip (S : Space A M) (x : M) (i j : Cell) := (S.test (valid S x i j) x).choose

theorem clip_on {x : M} {i j : Cell} (h : p ≤ valid S x i j) :
    p ≤ S.eq (clip S x i j) x :=
  h.trans (S.test _ _).choose_spec.1

theorem clip_order (S : Space A M) (x : M) (i j : Cell) (k : ℤ)
    (he : valid S x i j ≤ S.eq (k • x) 0) : p ≤ S.eq (k • clip S x i j) 0 := by
  refine Pad.split (valid S x i j) (inf_le_right.trans (S.trans (S.scale (clip_on le_rfl) k) he)) ?_
  have hh : (valid S x i j)ᶜ ≤ S.eq (clip S x i j) 0 := (S.test _ _).choose_spec.2
  simpa only [smul_zero] using S.scale ((inf_le_right : p ⊓ _ ≤ _).trans hh) k

def clipped (S : Space A M) (t : Cell → Cell → M) : Cells S :=
  ⟨fun i j => clip S (t i j) i j,fun _ _ => clip_order _ _ _ _ _ inf_le_left,
    fun _ _ => clip_order _ _ _ _ _ inf_le_right⟩

variable (D : Cells S)
def run (x y : Block) : M := applyBlock (fun i => applyBlock (D.value i) y) x

theorem left_kill (y : Block) : Killed S (fun i => applyBlock (D.value i) y) :=
  fun i => word_kill S (repr y) _ (fun j => D.left j i)

theorem addLeft (x y z : Block) : p ≤ S.eq (D.run (x+y) z) (D.run x z + D.run y z) :=
  (D.left_kill z).add x y

theorem addRight (x y z : Block) : p ≤ S.eq (D.run x (y+z)) (D.run x y + D.run x z) :=
  word_add S (repr x) fun i => (D.right i).add y z

theorem cell (i j : Cell) : p ≤ S.eq (D.run (unitCell i) (unitCell j)) (D.value i j) :=
  S.trans ((D.left_kill (unitCell j)).onUnit i) ((D.right i).onUnit j)

def op (x y : Part A) : M := S.mix x fun a => S.mix y fun b => D.run a b

theorem atOp {x y : Part A} {a b : Block} (ha : p ≤ x.piece a) (hb : p ≤ y.piece b) :
    p ≤ S.eq (D.op x y) (D.run a b) :=
  S.trans (ha.trans (S.atMix x _ a)) (hb.trans (S.atMix y _ b))

theorem congr {x y z t : Part A} (he : p ≤ x.agree z) (hf : p ≤ y.agree t) :
    p ≤ S.eq (D.op x y) (D.op z t) := by
  refine local_order fun q hq hqp => ?_
  obtain ⟨r,hr,hrq,a,ha⟩ := decideAt x hq
  obtain ⟨s,hs,hsr,b,hb⟩ := decideAt y hr
  have sp := hsr.trans (hrq.trans hqp)
  exact ⟨s,hs,hsr.trans hrq,S.trans (D.atOp (hsr.trans ha) hb)
    (S.symm (D.atOp (atOf (sp.trans he) (hsr.trans ha)) (atOf (sp.trans hf) hb)))⟩

theorem bilinear : Bi (discrete A Block) (discrete A Block) S D.op := by
  refine ⟨fun z => ⟨fun e => D.congr e ((discrete A Block).refl (x := z)),?_⟩,
    fun z => ⟨fun e => D.congr ((discrete A Block).refl (x := z)) e,?_⟩⟩ <;>
    intro p x y <;> refine local_order fun q hq _ => ?_ <;>
    obtain ⟨r,hr,hrq,a,ha⟩ := decideAt x hq <;>
    obtain ⟨s,hs,hsr,b,hb⟩ := decideAt y hr <;>
    obtain ⟨t,ht,hts,c,hc⟩ := decideAt z hs <;>
    have hx := hts.trans (hsr.trans ha) <;> have hy := hts.trans hb
  · exact ⟨t,ht,hts.trans (hsr.trans hrq),S.trans (D.atOp (addAt hx hy) hc)
      (S.trans (D.addLeft a b c) (S.symm (S.add (D.atOp hx hc) (D.atOp hy hc))))⟩
  · exact ⟨t,ht,hts.trans (hsr.trans hrq),S.trans (D.atOp hc (addAt hx hy))
      (S.trans (D.addRight c a b) (S.symm (S.add (D.atOp hc hx) (D.atOp hc hy))))⟩

def product (x y : Row A) (n : ℕ) := D.op (x n) (y n)

theorem product_bi : Bi (inner A) (inner A) S.reduced D.product := by
  refine ⟨fun z => ⟨fun e => later e fun n => (D.bilinear.left (z n)).congr inf_le_right,
    fun x y => late 0 fun n _ => (D.bilinear.left (z n)).add (x n) (y n)⟩,
    fun z => ⟨fun e => later e fun n => (D.bilinear.right (z n)).congr inf_le_right,
    fun x y => late 0 fun n _ => (D.bilinear.right (z n)).add (x n) (y n)⟩⟩
end Cells
end IU.Model1636.Integral
