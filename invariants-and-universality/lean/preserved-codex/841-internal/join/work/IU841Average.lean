import IU841Constant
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


theorem repeatedGrid (h : d.Inputs K) (m k : NatI h.zf) :
    Sums h.zf (fun _ => grid h m k) (fun i => grid h m (k*i)) := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h.zf
  let R (i x : M) := ∃ j, IU842.nprod d.w k.val i j ∧ gridCode d m.val j x
  have eq (i : NatI h.zf) (x : M) : R i.val x ↔ x = (grid h m (k*i)).val := by
    rw [← gridCodeIff]
    exact ⟨fun ⟨_,kj,g⟩ => z.prodUnique kj (NN.mul k i) ▸ g,
      fun g => ⟨_,NN.mul k i,g⟩⟩
  obtain ⟨f,ff,ef⟩ := z.assign d.w R (by fm) (IU842.cut d.z d.w)
    (fun i ni => ⟨_,(eq ⟨i,ni⟩ _).mpr rfl,fun _ t => (eq ⟨i,ni⟩ _).mp t⟩)
    (fun _ _ _ ⟨_,_,_,_,c,_⟩ => c)
  exact ⟨⟨f,ff,fun i => (ef _ _).mpr ⟨i.nat,(eq i _).mpr rfl⟩⟩,
    by rw [mul_zero,gridZero],fun i => by rw [NN.mulNext,gridAdd]⟩

theorem averageGrid (h : d.Inputs K) (m k i : NatI h.zf) (pos : 0 < i) :
    (grid h m (k*i)).divN pos = grid h m k := by
  apply Mass.ext
  apply (zf842 h.zf).cutExt ((grid h m (k*i)).divN pos).ok (grid h m k).ok
  intro a b t
  let p := Q.ofRat (zf842 h.zf) t
  change p.below ((grid h m (k*i)).divN pos).val ↔ p.below (grid h m k).val
  unfold grid
  rw [Mass.readDiv,Mass.rational,Mass.rational]
  change i*p.n*Dn h m < k*i*p.d ↔ p.n*Dn h m < k*p.d
  rw [mul_comm k i,mul_assoc,mul_assoc,mul_lt_mul_iff_right₀ pos]

theorem averageConst {a : Money h.zf} (s : Sums h.zf (fun _ => a) v) (n : NatI h.zf) :
    approx h n v = a := by
  obtain ⟨x,mx,_⟩ := matchBack h a.ok
  obtain ⟨nx,_,fx⟩ := (matchIff h).mp mx
  have fx' : fits h nx.1 a := fx
  apply le_antisymm
  · apply NN.squeeze
    intro i
    let k := (dig h.zf nx.1 i).next
    have u := sumLe s (repeatedGrid h i k) (Dn h n) (fun _ _ => (fx' i).2.le)
    have t := Mass.divMono (denomPos h n) u
    rw [averageGrid h] at t
    refine t.trans ?_
    change high h nx.1 i ≤ a + i.fee
    rw [highEq]
    exact add_le_add (fx' i).1 (gridSmall h i)
  · apply fitsLe h fx'
    intro i
    have u := sumLe (repeatedGrid h i (dig h.zf nx.1 i)) s (Dn h n)
      (fun _ _ => (fx' i).1)
    have t := Mass.divMono (denomPos h n) u
    rw [averageGrid h] at t
    exact t

theorem sumsAdd {w z : NatI h.zf → Money h.zf} (s : Sums h.zf u v) (t : Sums h.zf w z) :
    Sums h.zf (fun i => u i + w i) (fun i => v i + z i) :=
  ⟨trackedAdd h.zf s.tr t.tr,by rw [s.zero,t.zero,add_zero],
    fun i => by rw [s.next,t.next,add_add_add_comm]⟩
end
end IU841.Link
