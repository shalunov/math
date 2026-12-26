import IU844Times
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w i j k l n m a b c d e f g X Y Z : M}
set_option maxHeartbeats 23000000
set_option maxRecDepth 6800

/-- Arithmetic in a specified model. The zero and one objects are chosen
once and the natural domain is the model's own inductive set. -/
structure Arithmetic (M : Type u) [L.Structure M] where
  w : M
  zero : M
  one : M
  zf : ZF M
  hw : Omega w
  ez : EmptySet zero
  so : Succ zero one

structure Num (A : Arithmetic M) where
  val : M
  mem : val ∈ᵐ A.w

namespace Num
variable {A : Arithmetic M} {x y : Num A}

theorem ext (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

instance : Zero (Num A) := ⟨⟨A.zero,A.zf.zmem A.hw A.ez⟩⟩
instance : One (Num A) := ⟨⟨A.one,A.zf.smem A.hw (A.zf.zmem A.hw A.ez) A.so⟩⟩
instance : LE (Num A) := ⟨fun u v => Sub u.val v.val⟩
instance : LT (Num A) := ⟨fun u v => u.val ∈ᵐ v.val⟩
noncomputable instance : Add (Num A) :=
  ⟨fun x y => ⟨_,(A.zf.addExists A.hw x.mem y.mem).choose_spec.1.1⟩⟩
noncomputable instance : Mul (Num A) :=
  ⟨fun x y => ⟨_,(A.zf.mulExists A.hw x.mem y.mem).choose_spec.1.1⟩⟩

theorem add (x y : Num A) : NAdd x.val y.val (x+y).val :=
  (A.zf.addExists A.hw x.mem y.mem).choose_spec.1.2
theorem mul (x y : Num A) : NMul x.val y.val (x*y).val :=
  (A.zf.mulExists A.hw x.mem y.mem).choose_spec.1.2
theorem add_eq (x y z : Num A) (h : NAdd x.val y.val z.val) : x+y = z :=
  ext ((add x y).unique h A.zf A.hw (x+y).mem z.mem)
theorem mul_eq (x y z : Num A) (h : NMul x.val y.val z.val) : x*y = z :=
  ext ((mul x y).unique h A.zf A.hw (x*y).mem z.mem)
theorem comm_add (x y : Num A) : x + y = y + x := add_eq _ _ _ (add y x).flip
theorem comm_mul (x y : Num A) : x * y = y * x := mul_eq _ _ _ ((mul y x).flip A.zf)
theorem add_z (x : Num A) : x + 0 = x := add_eq _ _ _ (NAdd.zero A.zf _ A.ez)
theorem mul_z (x : Num A) : x * 0 = 0 := mul_eq _ _ _ (NMul.zero A.zf _ A.ez)

theorem succ (x : Num A) : Succ x.val (x+1).val := by
  obtain ⟨k,sk,kw⟩ := A.hw.1.2 _ x.mem
  have p := NAdd.zero A.zf x.val A.ez
  have h := add_eq x 1 ⟨k,kw⟩ (p.succ A.zf A.so sk)
  rw [h]
  exact sk

theorem add_s (x y : Num A) : x + (y+1) = x+y+1 :=
  add_eq _ _ _ ((add x y).succ A.zf (succ y) (succ (x+y)))
theorem mul_s (x y : Num A) : x * (y+1) = x*y+x :=
  mul_eq _ _ _ ((mul x y).succ A.zf A.hw (succ y) (add (x*y) x) (x*y+x).mem)

/-- Induction restricted to a definable predicate on the internal natural domain.
The displayed relation is a first-order witness for the dependent predicate. -/
theorem induction (P : Num A → Prop) (R : M → Prop)
    (dr : PredD (fun v : Fin 1 → M => R (v 0)))
    (iff : ∀ n, P n ↔ R n.val) (base : P 0) (step : ∀ n, P n → P (n+1)) :
    ∀ x, P x := by
  intro x
  refine (iff x).2 (A.zf.inductionOn A.hw R dr ?_ ?_ _ x.mem)
  · intro z ez
    obtain rfl := A.zf.emptyUnique ez A.ez
    exact (iff 0).1 base
  · intro a b aw sb ra
    let i : Num A := ⟨a,aw⟩
    obtain rfl := A.zf.succUnique sb (succ i)
    exact (iff (i+1)).1 (step i ((iff i).2 ra))

theorem assoc_add (x y z : Num A) : x+y+z = x+(y+z) := by
  let R := fun i => ∃ j k, NAdd y.val i j ∧ NAdd x.val j k ∧ NAdd (x+y).val i k ∧
    j ∈ᵐ A.w ∧ k ∈ᵐ A.w
  refine induction (fun i => x+y+i = x+(y+i)) R ?_ ?_ ?_ ?_ z
  · unfold R
    repeat' first | apply FO.add | in_step
  · intro i
    constructor
    · intro h
      exact ⟨_,_,add y i,add x (y+i),h ▸ add (x+y) i,(y+i).mem,(x+(y+i)).mem⟩
    · rintro ⟨j,k,h,p,q,jw,kw⟩
      have hj := add_eq y i ⟨j,jw⟩ h
      rw [hj]
      exact (add_eq _ _ ⟨k,kw⟩ q).trans (add_eq _ _ ⟨k,kw⟩ p).symm
  · rw [add_z,add_z]
  · intro i ih
    rw [add_s,add_s,add_s,ih]

noncomputable instance : LinearOrder (Num A) where
  le_refl x := Sub.refl x.val
  le_trans _ _ _ := Sub.trans
  le_antisymm _ _ h g := ext (A.zf.extSub h g)
  le_total x y := A.zf.comparable A.hw x.mem y.mem
  lt_iff_le_not_ge x y := by
    constructor
    · exact fun h => ⟨A.zf.transitiveNat A.hw y.mem _ h,fun g => A.zf.not_mem_self _ (g _ h)⟩
    · rintro ⟨h,g⟩
      rcases (A.zf.natLE A.hw x.mem y.mem).1 h with p|p
      · exact p
      · exact absurd (show Sub y.val x.val from p ▸ Sub.refl _) g
  toDecidableLE := Classical.decRel _

end Num
end IU844
