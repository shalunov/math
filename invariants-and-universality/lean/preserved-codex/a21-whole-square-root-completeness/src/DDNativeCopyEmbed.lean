import DDNativeCopies

namespace ToralAbC.Nested.Descent.Shift.Paired.Native
open Function

abbrev CopyIx (M B C l q : Nat) := Fin M × Fin B × Fin C × Fin (l-1) × Fin q

def copyAt {M B C l q : Nat} (rho : Fin M → Fin B → Nat) (hs : ∀ m d, rho m d ≤ q)
    (i : CopyIx M B C l q) : Fin (M*B*C*l*q) := by
  rcases i with ⟨m,d,z,v,t⟩
  let u := q-rho m d+v.val*q+t.val
  have hu : u < l*q := offset_copy_bound (hs m d) v t
  refine ⟨cellBase q l m d z + u, ?_⟩
  have h := tick_bound (B:=B) (C:=C) (L:=1) (Q:=l*q) m.isLt d.isLt z.isLt
    (show 0 < 1 by decide) hu
  simpa [tick,cellBase,Nat.mul_assoc] using h

theorem copyAt_injective {M B C l q : Nat} (rho : Fin M → Fin B → Nat)
    (hs : ∀ m d, rho m d ≤ q) : Injective (copyAt (C:=C) (l:=l) rho hs) := by
  rintro ⟨m,d,z,v,t⟩ ⟨m',d',z',v',t'⟩ he
  let u := q-rho m d+v.val*q+t.val
  let u' := q-rho m' d'+v'.val*q+t'.val
  have hu : u < l*q := offset_copy_bound (hs m d) v t
  have hu' : u' < l*q := offset_copy_bound (hs m' d') v' t'
  have hflat :
      tick B C 1 (l*q) m.val d.val z.val 0 u =
      tick B C 1 (l*q) m'.val d'.val z'.val 0 u' := by
    simpa [copyAt,tick,cellBase,Nat.mul_assoc,u,u'] using congrArg Fin.val he
  obtain ⟨hm,hd,hz,_,hh⟩ := tick_eq d.isLt d'.isLt z.isLt z'.isLt (by decide) (by decide) hu hu' hflat
  have hm' : m = m' := Fin.ext hm
  have hd' : d = d' := Fin.ext hd
  have hz' : z = z' := Fin.ext hz
  subst m'
  subst d'
  subst z'
  dsimp [u,u'] at hh
  obtain ⟨hv,ht⟩ := digit_eq t.isLt t'.isLt (show v.val*q+t.val = v'.val*q+t'.val by omega)
  have hv' : v = v' := Fin.ext hv
  have ht' : t = t' := Fin.ext ht
  subst v'
  subst t'
  rfl

theorem copyIx_card {M B C l q : Nat} :
    Fintype.card (CopyIx M B C l q) = M*B*C*(l-1)*q := by
  simp only [Fintype.card_prod,Fintype.card_fin]
  ac_rfl

#print axioms copyAt_injective
#print axioms copyIx_card
end ToralAbC.Nested.Descent.Shift.Paired.Native
