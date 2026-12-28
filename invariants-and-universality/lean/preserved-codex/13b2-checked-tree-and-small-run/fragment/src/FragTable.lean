import FragMask
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

namespace Bits
open Cross (numeral)
variable {n d m a' b' : Nat} {s u v : V.obj}

def lookup (r : List Nat) (i : Nat) := r[i]?.getD 0

structure Table (V : ZFCModel.{0}) (s : V.obj) (n d : Nat) (r : List Nat) : Prop where
  length : r.length = 2^d
  bound : ∀ j < 2^d, lookup r j < 2^n
  minimal : ∀ k < d, ∃ i < 2^d, ∃ j < 2^d,
    i % 2^k = j % 2^k ∧ lookup r i ≠ lookup r j
  read : ∀ x a, Mask V d x a → ∀ v, Out V V.omega (C V) s (numeral V n) x v →
    Mask V n v (lookup r a)

theorem lookup_mask (t : Term V V.omega (C V) s (numeral V n) (numeral V d)) (a : Fin (2^d)) :
    ∃ b : Fin (2^n), ∀ x, Mask V d x a.val → ∀ v,
      Out V V.omega (C V) s (numeral V n) x v → Mask V n v b.val := by
  obtain ⟨y,_,_,m⟩ := sample_mask V a.isLt
  obtain ⟨u,o,_,h⟩ := term_total t (natural V d) y
  obtain ⟨b,p⟩ := mask V n u
  refine ⟨⟨b,p.1⟩,?_⟩
  intro x e v w
  have eq := h _ (term_local t w ((same e m).mpr rfl))
  exact eq.symm ▸ p

theorem table (t : Term V V.omega (C V) s (numeral V n) (numeral V d)) :
    ∃ r, Table V s n d r := by
  choose f h using lookup_mask t
  let r := List.ofFn fun a => (f a).val
  have val (a) (b : a < 2^d) : lookup r a = (f ⟨a,b⟩).val := by
    simp [lookup,r,b]
  have read (x a) (m : Mask V d x a) (v) (o : Out V V.omega (C V) s (numeral V n) x v) :
      Mask V n v (lookup r a) := by
    rw [val a m.1]
    exact h _ _ m _ o
  refine ⟨r,by simp [r],fun i b => by rw [val i b]; exact (f _).isLt,?_,read⟩
  intro k b
  obtain ⟨x,u,y,v,_,_,e,p,q,z⟩ := term_min t (natural V d) (lower V b)
  obtain ⟨i,a⟩ := mask V d x
  obtain ⟨j,c⟩ := mask V d y
  refine ⟨i,a.1,j,c.1,(low a c b.le).mp e,?_⟩
  intro eq
  have sub (x v) (w : Out V V.omega (C V) s (numeral V n) x v) :
      V.sub v (numeral V n) := by
    obtain ⟨_,_,l,o⟩ := term_total t (natural V d) x
    exact (o _ w).symm ▸ l
  exact z (bits_eq (sub _ _ p) (sub _ _ q)
    ((same (read _ _ a _ p) (read _ _ c _ q)).mpr eq))
end Bits

end IU13B2.Dyadic.Fragment
