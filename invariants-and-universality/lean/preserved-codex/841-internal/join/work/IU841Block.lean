import IU841RowInterval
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


theorem trackedLeTail (z : d.ZF) {u v : NatI z → Money z} (tu : tracked z u)
    (tv : tracked z v) (i : NatI z) (le : u i ≤ v i)
    (step : ∀ j, i ≤ j → u j ≤ v j → u j.next ≤ v j.next) :
    ∀ j, i ≤ j → u j ≤ v j := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨a,fa,ea⟩ := tu
  obtain ⟨b,fb,eb⟩ := tv
  refine internalTail z (fun j => u j ≤ v j)
    (fun t => ∀ x y, IU842.G a t x → IU842.G b t y → IU842.sub x y)
    (by fm) ?_ i le step
  intro j
  refine ⟨fun e _ _ ax by' => ?_,fun e => e _ _ (ea j) (eb j)⟩
  rw [fa.unique ax (ea j) j.nat,fb.unique by' (eb j) j.nat]
  exact e

theorem advance (z : d.ZF) {u : NatI z → Money z} (tu : tracked z u) (k : NatI z) :
    tracked z (fun i => u (k+i)) := by
  have : Nonempty M := ⟨d.z⟩
  exact trackedReindex z tu (fun i => k+i)
    (fun i j => IU842.nsum d.z d.w k.val i j) (by fm)
    (fun i _ => ⟨fun r => (zf842 z).sumUnique r (NN.add k i),fun e => e.symm ▸ NN.add k i⟩)

theorem sumBlock {w z r : NatI h.zf → Money h.zf} {a : Money h.zf}
    (s : Sums h.zf u v) (t : Sums h.zf w z) (q : Sums h.zf (fun _ => a) r)
    (k l n : NatI h.zf) (kl : k+l ≤ n) (le : ∀ i, u i ≤ w i)
    (gap : ∀ i, k ≤ i → i < k+l → u i + a ≤ w i) :
    v n + r l ≤ z n := by
  have bound : v (k+l) + r l ≤ z (k+l) := by
    apply trackBound h.zf (trackedAdd h.zf (advance h.zf s.tr k) q.tr)
      (advance h.zf t.tr k) l
    · rw [add_zero,q.zero,add_zero]
      exact sumLe s t k (fun i _ => le i)
    · intro i il ih
      rw [NN.addNext,s.next,t.next,q.next,add_add_add_comm]
      exact add_le_add ih (gap _ (le_add_of_nonneg_right (NN.nonneg _)) (NN.addStrict il _))
  apply trackedLeTail h.zf (trackedAdd h.zf s.tr (trackedConst h.zf (r l)))
    t.tr (k+l) bound _ n kl
  intro j _ ih
  rw [s.next,t.next,add_right_comm]
  exact add_le_add ih (le _)

theorem successiveDiv (h : d.Inputs K) (a : Money h.zf) (n m : NatI h.zf) :
    a.divN (denomPos h (n+m)) = (a.divN (denomPos h m)).divN (denomPos h n) := by
  apply Mass.ext
  apply (zf842 h.zf).cutExt (a.divN (denomPos h (n+m))).ok
    ((a.divN (denomPos h m)).divN (denomPos h n)).ok
  intro b c bc
  let p := Q.ofRat (zf842 h.zf) bc
  change p.below (a.divN (denomPos h (n+m))).val ↔
    p.below ((a.divN (denomPos h m)).divN (denomPos h n)).val
  rw [Mass.readDiv,Mass.readDiv,Mass.readDiv]
  have e : p.timesN (Dn h (n+m)) = (p.timesN (Dn h n)).timesN (Dn h m) := by
    unfold Q.timesN
    rw [denomAdd,mul_comm (Dn h n),mul_assoc]
  rw [e]

theorem blockGain {w z : NatI h.zf → Money h.zf}
    (s : Sums h.zf u v) (t : Sums h.zf w z) (n m k : NatI h.zf) (a : Money h.zf)
    (kt : k.next ≤ Dn h n) (le : ∀ i, u i ≤ w i)
    (gap : ∀ i, k*Dn h m ≤ i → i < k.next * Dn h m → u i + a ≤ w i) :
    approx h (n+m) v + a.divN (denomPos h n) ≤ approx h (n+m) z := by
  obtain ⟨r,q⟩ := sumsExist h.zf (trackedConst h.zf a)
  have e : k * Dn h m + Dn h m = k.next * Dn h m := by
    rw [← NN.addOne,add_mul,one_mul]
  have kl : k * Dn h m + Dn h m ≤ Dn h (n+m) := by
    rw [e,denomAdd]
    exact mul_le_mul_of_nonneg_right kt (NN.nonneg _)
  have b := Mass.divMono (denomPos h (n+m))
    (sumBlock (h := h) s t q _ _ _ kl le (fun i ki il => gap i ki (e ▸ il)))
  have eq : (r (Dn h m)).divN (denomPos h (n+m)) = a.divN (denomPos h n) := by
    rw [successiveDiv h]
    exact congrArg (fun t : Money h.zf => t.divN (denomPos h n)) (averageConst (h := h) q m)
  rw [Mass.divAdd,eq] at b
  exact b
end
end IU841.Link
