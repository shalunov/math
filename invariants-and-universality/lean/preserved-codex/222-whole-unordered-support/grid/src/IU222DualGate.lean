import IU222DelayAction
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Switch
set_option maxHeartbeats 8000000
variable {T L : N M → Real M → N M} {f g : Fn M} {k n b d i j p q a : N M}
    {G : M.obj} {x C E r s u v w : Real M} {P Q : Real M → Prop}
    {Y F : Real M → Real M}


open IU863.Labels.Walsh Lean.Grind.OrderedRing
set_option maxHeartbeats 12000000
variable {m c h : N M} {A₀ B₀ : Real M → Z M}

def dualBit (q p m : N M) (s : Real M) (i : N M) :=
  if plus (delay q) i < m ∧ tint (plus (delay q) i) = p
  then bx (bit s i) (bit s (plus (delay q) i)) else bit s i

def dual (q p m : N M) (s : Real M) := tape (dualBit q p m s)

theorem dualBitD {q p m i : Γ → N M} {s : Γ → Real M}
    (u : Num A q) (v : Num A p) (w : Num A m) (t : RV A s) (l : Num A i) :
    Num A (fun z => dualBit (q z) (p z) (m z) (s z) (i z)) := by
  let j := (delayD u).add l
  exact Num.cond ((j.lt w).and ((tintD j).eq v)) ((bitD t l).bx (bitD t j)) (bitD t l)

theorem dualD {q p m : Γ → N M} {s : Γ → Real M}
    (u : Num A q) (v : Num A p) (w : Num A m) (t : RV A s) :
    RV A (fun z => dual (q z) (p z) (m z) (s z)) :=
  FnV.tape (dualBitD u.up v.up w.up t.up (Num.norm (V.last A)))

theorem dual_bit (q p m : N M) (s : Real M) (i : N M) :
    bit (dual q p m s) i = dualBit q p m s i := by
  have u : Inside (dualBit q p m s) :=
    graph_exists (dualBitD (Num.const _) (Num.const _) (Num.const _) (RV.const _) (Num.norm (V.root _)))
  rw [dual,u.bit_tape]; unfold dualBit; split
  · exact bx_norm _ _
  exact bit_bool _ _

theorem dual_keeps (e : tint i = p) (q m : N M) (s : Real M) :
    bit (dual q p m s) i = bit s i := by
  rw [dual_bit,dualBit,ite_eq_right (fun w => different q i (w.2.trans e.symm))]

theorem dual_invol (q p m : N M) (s : Real M) : dual q p m (dual q p m s) = s := by
  apply Real.by_bit; intro i
  rw [dual_bit,dualBit,dual_bit,dualBit]
  by_cases e : plus (delay q) i < m ∧ tint (plus (delay q) i) = p
  · rw [ite_eq_left e,ite_eq_left e,dual_keeps e.2]
    rcases bit_cases s i with a|a <;> rcases bit_cases s (plus (delay q) i) with b|b <;>
      simp [a,b,bx,IU823FO.bool,nz]
  simp only [ite_eq_right e]

theorem dual_agree (q p : N M) (e : Agree r s m) :
    Agree (dual q p m r) (dual q p m s) m := by
  intro i u
  rw [dual_bit,dual_bit,dualBit,dualBit,e i u]
  by_cases t : plus (delay q) i < m ∧ tint (plus (delay q) i) = p
  · rw [e _ t.1]
  simp only [ite_eq_right t]

theorem dual_end (q p m : N M) (s : Real M) :
    bit (dual q p (S m) s) m = bit s m := by
  have u : m < plus (delay q) m := by rw [delay,sp]; exact ltS.mpr (leQ _ _)
  rw [dual_bit,dualBit,ite_eq_right (fun h => nlt (ltS.mp h.1) u)]

end Switch
end IU222FO.Decode
