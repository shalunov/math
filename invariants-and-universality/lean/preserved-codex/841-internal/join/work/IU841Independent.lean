import IU841Symmetry
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

variable {P f g m r L : M}
open IU842 (allY)

variable {n : M}

def projects (h : d.ZF) (r : M) (F : NatI h → NatI h) :=
  ∀ x y, ap r x y → ∀ i : NatI h, (E i.val y ↔ E (F i).val x)

theorem branchEqual (h : d.Inputs K) (space : spec P (fun x => sub x d.w))
    (lm : IU842.law d.z d.w (allY P) m) (fm' : FairMass h P m)
    (fr : fn (el P) (el P) r) (F : NatI h.zf → NatI h.zf)
    (inj : Function.Injective F) (pr : projects h.zf r F)
    (ln : IU842.law d.z d.w (allY P) n) (tr : transported r m n (allY P))
    (i : NatI h.zf) (x A B : M) (left : IU842.cyl P i.next.val x A)
    (right : ∀ w, E w B ↔ E w P ∧ IU842.agrees i.val x w ∧ ¬(E i.val x ↔ E i.val w)) :
    IU842.mass (zf842 h.zf) n A = IU842.mass (zf842 h.zf) n B := by
  have z := zf842 h.zf
  obtain ⟨t,ft,flip⟩ := flipExists h.zf space (F i).val
  have inv := flipInvariant h space lm fm' ft flip
  obtain ⟨a,ia⟩ := z.inverseExists (fn842.mpr fr) A
  obtain ⟨b,ib⟩ := z.inverseExists (fn842.mpr fr) B
  have eq (u v : M) (uv : ap t u v) : E u a ↔ E v b := by
    obtain ⟨s,⟨sp,us⟩,_⟩ := fr.2 u (apTyped ft.1 uv).1
    obtain ⟨w,⟨wp,vw⟩,_⟩ := fr.2 v (apTyped ft.1 uv).2
    have same : IU842.agrees i.val s w := by
      intro k ki
      let j : NatI h.zf := ⟨k,natSub h.zf i.nat _ ki⟩
      have ne : (F j).val ≠ (F i).val := fun e =>
        (show j < i from ki).ne (inj (NN.ext e))
      change E j.val s ↔ E j.val w
      rw [pr _ _ us,pr _ _ vw,flip _ _ uv _ (F j).nat]
      simp [ne]
    have opposite : E i.val w ↔ ¬ E i.val s := by
      rw [pr _ _ us,pr _ _ vw,flip _ _ uv _ (F i).nat]
      simp
    rw [invMem fr ia us,invMem fr ib vw,← eDef s A,left,right]
    constructor
    · rintro ⟨_,xs⟩
      refine ⟨wp,?_,?_⟩
      · exact (xs.restrict (fun _ b' => (i.step _).mpr (.inl b'))).trans same
      · have xi : E i.val x ↔ E i.val s := xs _ (NN.nextGt i)
        tauto
    · rintro ⟨_,xw,xe⟩
      refine ⟨sp,?_⟩
      intro k ki
      rcases (i.step _).mp ki with lt|e
      · exact xw.trans same.symm k lt
      · subst k
        change E i.val x ↔ E i.val s
        tauto
  have ab : IU842.inverseImage t b a := by
    intro u
    constructor
    · intro ua
      obtain ⟨v,⟨_,uv⟩,_⟩ := ft.2 _ (invInside fr ia u ua)
      exact ⟨v,uv,(eq _ _ uv).mp ua⟩
    · rintro ⟨v,uv,vb⟩
      exact (eq _ _ uv).mpr vb
  have sa : sub A P := fun _ y => ((left _).mp y).1
  have sb : sub B P := fun _ y => ((right _).mp y).1
  rw [← pushMass h.zf lm ln tr sa ia,← pushMass h.zf lm ln tr sb ib]
  exact pushMass h.zf lm lm inv (invInside fr ib) ab
end
end IU841.Link
