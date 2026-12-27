import IU222PersistentTag
import IU863Center
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Expansion
open IU863.Labels.Walsh Lean.Grind.OrderedRing
set_option maxHeartbeats 14000000
variable {m l a b : N M} {s t : Real M} {P Q : Real M → Prop}
    {F C : Real M → Z M} {G : N M → Real M → Z M}


def Returns (m : N M) (s : Real M) (a : N M) :=
  ∃ p, Peak m s p ∧ lo p = port (partner a)

theorem returnsD (m : N M) {s : Γ → Real M} {a : Γ → N M} (v : RV A s) (u : Num A a) :
    D A (fun z => Returns m (s z) (a z)) := by
  let p := Num.norm (V.last A)
  let i := Num.norm (V.last A.up)
  let b := (bitD v.up.up i).eq (Num.const 1)
  let z := i.lt (Num.const m)
  apply D.exN
  exact ((D.exN (z.and (b.and (i.hi.eq p.up)))).and
    (D.allN (z.imp (b.imp (i.hi.le p.up))))).and (p.lo.eq (partnerD u.up).s.s)

theorem returns_move (e : Agree s t m) (a : N M) : Returns m s a → Returns m t a := by
  rintro ⟨p,⟨⟨i,l,r,z⟩,q⟩,w⟩
  exact ⟨p,⟨⟨i,l,(e i l).symm.trans r,z⟩,fun j h v => q j h ((e j h).trans v)⟩,w⟩

theorem unique_return (x : Returns m s a) (y : Returns m s b) : a = b := by
  obtain ⟨p,e,r⟩ := x
  obtain ⟨q,h,t⟩ := y
  rw [anti (e.le h) (h.le e)] at r
  have k := congrArg partner (port_inj (r.symm.trans t))
  rwa [partner_partner,partner_partner] at k

def wire (a : N M) := columnStep (gen a)

theorem wired (m : N M) : ∃ l, m ≤ l ∧ ∀ a, a < ev (half M) →
    Wires m l (wire a) (shifts a) := by
  obtain ⟨w,u⟩ := shift_modulus (half M) m
  refine ⟨plus m w,leP _ _,fun a v =>
    ⟨fun _ _ _ e => shiftsD (Num.const _) e,(step_comp (gen_comp (tag 0) a)).1,?_,
      fun r i => reindex_bit (step_comp (gen_comp r a)).1 r i,
      fun r s g => u a v r s (g.mono (leQ _ _))⟩⟩
  intro i j h
  have b := back_step (gen_back a)
  exact (b i).symm.trans ((congrArg (columnBack (gen (partner a))) h).trans (b j))

theorem separate (d : a ≠ b) (h : ¬IU863.Labels.Walsh.Empty m s)
    (k : ¬IU863.Labels.Walsh.Empty m t) (u : ¬Returns m s a) (v : ¬Returns m t b) :
    Different m s t (wire a) (wire b) := by
  obtain ⟨p,g⟩ := peak_exists h
  obtain ⟨q,f⟩ := peak_exists k
  obtain ⟨i,y,z,rfl⟩ := g.1
  obtain ⟨j,Y,Z,rfl⟩ := f.1
  by_cases w : member m t (wire b) (wire a i)
  · by_cases R : member m s (wire a) (wire b j)
    · obtain ⟨r,l,c,e⟩ := w
      obtain ⟨o,L,C,H⟩ := R
      have E := congrArg hi e
      have V := congrArg hi H
      simp only [wire,columnStep,hi_cp] at E V
      exact (impossible_cross d (fun z => u ⟨_,g,z⟩) (fun z => v ⟨_,f,z⟩)
        (f.2 _ l c) (g.2 _ L C) E.symm V.symm).elim
    exact ⟨_,.inr ⟨⟨j,Y,Z,rfl⟩,R⟩⟩
  exact ⟨_,.inl ⟨⟨i,y,z,rfl⟩,w⟩⟩

end Expansion
end IU222FO.Decode
