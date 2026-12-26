import IU841SublawExchange
import IU844Cuts
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}

open Data (layer)
variable {h : d.Inputs K} {n : NatI h.zf} {u v : NatI h.zf → Money h.zf}

open IU842 (mass)
variable {T A B : M}
variable {P p t U V W J R : M}
variable {F : M}
open IU844 (Maps App Graph)
variable {i j k b Z D : M}


theorem bridge844 (z : d.ZF) : IU844.Bridge d.z d.w :=
  ⟨zf844 z,(zf842 z).empty,omega844 z⟩

def arith844 (z : d.ZF) : IU844.Arithmetic M :=
  ⟨d.w,d.z,d.o,zf844 z,omega844 z,(zf842 z).empty,z.one⟩

open IU844 in
theorem power844 (h : d.Inputs K) (n : NatI h.zf) :
    IU844.NExpTwo n.val (Dn h n).val := by
  let A := arith844 h.zf
  let N (i : NatI h.zf) : IU844.Num A := ⟨i.val,i.nat⟩
  let R (i : M) := ∃ k, App d.I i k ∧ NExpTwo i k ∧ Mem k d.w
  have eq (i : IU844.Num A) : App d.I i.val (pow2 i).val := by
    refine IU844.Num.induction (fun j => App d.I j.val (pow2 j).val) R ?_ ?_ ?_ ?_ i
    · unfold R
      repeat' first | apply FO.expTwo | in_step
    · intro j
      refine ⟨fun t => ⟨_,t,pow2_exp j,(pow2 j).mem⟩,?_⟩
      rintro ⟨k,jk,pk,kw⟩
      rw [IU844.Num.pow_eq j ⟨k,kw⟩ pk]
      exact jk
    · rw [pow2_zero]
      exact h.unitCode.2.1
    · intro j ih
      let k : NatI h.zf := ⟨(pow2 j).val,(pow2 j).mem⟩
      let l : NatI h.zf := ⟨j.val,j.mem⟩
      have dk : Dn h l = k := NN.ext (apUnique h.unitCode.1.1 (digitAt h.zf _ l) ih)
      have sv : l.next.val = (j+1).val := h.zf.unique l.step (IU844.Num.succ j)
      have sum : (k+k).val = (pow2 j + pow2 j).val :=
        ((bridge844 h.zf).add k k).unique (IU844.Num.add _ _) (zf844 h.zf)
          (omega844 h.zf) (k+k).nat (pow2 j + pow2 j).mem
      have t : ap d.I l.next.val (Dn h l.next).val := digitAt h.zf _ _
      rw [sv,denomStep,dk,sum] at t
      rw [pow2_next]
      exact t
  have e : (pow2 (N n)).val = (Dn h n).val :=
    apUnique h.unitCode.1.1 (eq (N n)) (digitAt h.zf _ _)
  rw [← e]
  exact pow2_exp (N n)

theorem dyadic844 (h : d.Inputs K) (n : NatI h.zf) :
    IU844.Dyadic d.w n.val (grid h n 1).val := by
  let z := bridge844 h.zf
  let D := Dn h n
  refine ⟨D.val,D.nat,power844 h n,?_⟩
  intro r
  have atRat (q : Frac h.zf) (o : IU844.Ordered q.n.val q.d.val r) :
      IU844.Mem r (grid h n 1).val ↔ q.n * D < q.d := by
    refine (z.below q o).trans ((Mass.rational q (Q.grid (denomPos h n) 1)).trans ?_)
    change q.n * D < 1 * q.d ↔ _
    rw [one_mul]
  constructor
  · intro e
    have fin := z.real.mpr (grid h n 1).ok
    obtain ⟨other,o⟩ := z.present (fin.1 _ e)
    let q : Frac h.zf := other
    exact ⟨q.n.val,q.d.val,_,z.rat q o,(q.n * D).nat,z.mul q.n D,(atRat q o).mp e⟩
  · rintro ⟨a,b,u,fr,nu,mu,ub⟩
    let q := Q.ofRat (zf842 h.zf)
      (show IU842.rat d.z d.w a b from ⟨fr.1,fr.2.1,z.nonempty.mp fr.2.2.1⟩)
    apply (atRat q fr.2.2.2).mpr
    have e := mu.unique (z.mul q.n D) (zf844 h.zf) (omega844 h.zf) nu (q.n * D).nat
    rw [e] at ub
    exact ub
end
end IU841.Link
