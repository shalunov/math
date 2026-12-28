import FragTable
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

variable {r : List Nat}
theorem Table.output (q : Table V s n d r)
    (t : Term V V.omega (C V) s (numeral V n) (numeral V d)) (m : Mask V d x a') :
    Out V V.omega (C V) s (numeral V n) x v ↔
      V.sub v (numeral V n) ∧ Mask V n v (lookup r a') := by
  obtain ⟨y,l,w,p⟩ := term_total t (natural V d) x
  constructor
  · intro e
    exact ⟨(p _ e).symm ▸ w,q.read _ _ m _ e⟩
  rintro ⟨b,k⟩
  have eq := bits_eq w b ((same (q.read _ _ m _ l) k).mpr rfl)
  exact eq ▸ l

theorem Table.restore (q : Table V s n d r)
    (t : Term V V.omega (C V) s (numeral V n) (numeral V d))
    (hk : V.mem k V.omega) (a : V.mem u (C V)) (b : V.mem v (C V)) (m : Mask V d u a') :
    Row V s (numeral V n) k u v ↔ k = numeral V d ∧ V.sub u (numeral V d) ∧
      V.sub v (numeral V n) ∧ Mask V n v (lookup r a') := by
  constructor
  · intro e
    obtain ⟨l,h,w⟩ := t.1 _ hk _ a _ b e
    exact ⟨l,h,w,q.read _ _ m _ ⟨b,k,hk,u,a,e,fun _ _ => Iff.rfl⟩⟩
  rintro ⟨rfl,c,j⟩
  obtain ⟨w,b',e,_⟩ := t.2.1 _ a c
  have out : Out V V.omega (C V) s (numeral V n) u w :=
    ⟨b',_,hk,_,a,e,fun _ _ => Iff.rfl⟩
  have eq := bits_eq ((q.output t m).mp out).1 j.1
    ((same (q.read _ _ m _ out) j.2).mpr rfl)
  exact eq ▸ e
end Bits

end IU13B2.Dyadic.Fragment
