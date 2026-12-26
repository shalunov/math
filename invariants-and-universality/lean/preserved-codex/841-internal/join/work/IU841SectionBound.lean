import IU841OpenSection
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}


open IU842 (mass cyl)
variable {P p t A B D U H J : M}
variable {h : d.Inputs K}
variable {Z : M}

theorem openSectionBound (c : Paired h.zf P p t) (lm : IU842.law d.z d.w (allY P) m)
    (fair : FairMass h P m) (zu : sub Z U) (ou : IU842.opens d.w P U)
    (n : NatI h.zf) (hb : Heavy P p t m Z (grid h n 1).val B) :
    (mass (zf842 h.zf) m B).divN (denomPos h n) ≤ mass (zf842 h.zf) m U := by
  have z := zf842 h.zf
  let e := grid h n 1
  obtain ⟨f,ff,ef⟩ := largeSeq h.zf P p t m U e.val
  obtain ⟨D,dp,un⟩ := (z.fullField P).unions f ff
  have bd : sub B D := by
    intro y yb
    obtain ⟨yp,A,r,fy,ar,gt⟩ := (hb _).mp yb
    rw [← z.valMass lm ar] at gt
    obtain ⟨i,H,th,lt⟩ := openSection (h := h) c lm zu ou fy e (lt_of_not_ge gt)
    obtain ⟨C,ic⟩ := ff.val i.nat
    have hp : sub H P := fun _ sh => ((th _).mp sh).1
    exact (un _).mpr ⟨_,C,i.nat,ic,(ef _ _ ic _).mpr ⟨yp,H,_,th,z.atMass lm hp,lt.not_ge⟩⟩
  have gr : IU842.growing f := by
    intro i j V W ij iv jw y yv
    obtain ⟨yp,A,r,th,ar,gt⟩ := (ef _ _ iv _).mp yv
    obtain ⟨H,th'⟩ := thickExists h.zf P p t U y j
    have hp : sub H P := fun _ sh => ((th' _).mp sh).1
    have le := z.massMono lm (thickMono h.zf (ff.typed jw).1 ij th th') hp
    rw [← z.valMass lm ar] at gt
    exact (ef _ _ jw _).mpr ⟨yp,H,_,th',z.atMass lm hp,(lt_of_lt_of_le
      (show e < mass z m A from lt_of_not_ge gt) le).not_ge⟩
  obtain ⟨q,pq,_⟩ := z.lawPortionExists lm (denomPos h n)
  obtain ⟨lq,eq⟩ := (z.lawPortionIff lm (denomPos h n)).mp pq
  rw [← eq B (fun _ v => ((hb _).mp v).1)]
  apply (z.massMono lq bd dp).trans
  apply z.limitLe lq ff un gr dp
  intro i C ic
  rw [eq C (ff.typed ic).2]
  apply levelBound c lm fair ou.1 (ff.typed ic).2 ⟨i,(ff.typed ic).1⟩ n
  intro y yc
  obtain ⟨_,A,r,th,ar,gt⟩ := (ef _ _ ic _).mp yc
  rw [← z.valMass lm ar] at gt
  refine ⟨A,(lm.1.typed ar).1,(lt_of_not_ge gt).le,?_⟩
  intro V bv w wv
  obtain ⟨s,r,ws,wr,sa,yr⟩ := (bv w).mp wv
  exact ((th _).mp sa).2 w r ws wr yr

theorem smallCover (h : d.Inputs K) (space : spec P (fun x => sub x d.w))
    (lm : IU842.law d.z d.w (allY P) m) (zero : ap m Z d.z)
    (a : Money h.zf) (bd : ∀ U, sub Z U → IU842.opens d.w P U →
      a ≤ mass (zf842 h.zf) m U) : a = 0 := by
  have z := zf842 h.zf
  have zp : sub Z P := (lm.1.typed zero).1
  obtain ⟨b,e⟩ := cashSub h.zf a (mass z m P) (bd P zp (z.openFull P))
  have full : mass z m (z.remove P Z) = mass z m P := by
    have eq := z.massComplement lm zp
    rw [show mass z m Z = 0 from Mass.ext (z.valMass lm zero),zero_add] at eq
    exact eq
  have le : mass z m P ≤ b := by
    rw [← full]
    intro t ta
    obtain ⟨H,s,⟨hp,U,ou,u⟩,hr,hs,ts⟩ :=
      z.allRegular (ad842 h.zf h.ad) space lm (z.atMass lm (z.remSub P Z)) t ta
    have zu : sub Z U := fun w wz => (u w).mpr ⟨zp _ wz,fun wh =>
      ((z.remDef _ _ _).mp (hr _ wh)).2 wz⟩
    have sum := z.massComplement lm hp
    rw [z.remEq u,← e] at sum
    have hb : mass z m H ≤ b := by
      apply le_of_add_le_add_left (a := a)
      rw [← sum,add_comm a]
      exact add_le_add le_rfl (bd U zu ou)
    rw [← z.valMass lm hs] at ts
    exact hb t ts
  rw [← e] at le
  exact le_antisymm (le_of_add_le_add_right (le.trans (zero_add b).ge)) (Mass.nn _)

theorem heavyZero (c : Paired h.zf P p t) (lm : IU842.law d.z d.w (allY P) m)
    (fair : FairMass h P m) (zero : ap m Z d.z) (n : NatI h.zf)
    (hb : Heavy P p t m Z (grid h n 1).val B) :
    mass (zf842 h.zf) m B = 0 :=
  (Mass.divZeroIff _ (denomPos h n)).mp (smallCover h c.space lm zero _
    (fun _ zu ou => openSectionBound c lm fair zu ou n hb))
end
end IU841.Link
