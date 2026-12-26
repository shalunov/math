import IU845ProdAlgebra
import ICDensityBounds
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}
variable {i j k l m n f g p q u v t r s A B C D' H F R J K X T U Y : V}
noncomputable section
set_option maxRecDepth 7500
set_option maxHeartbeats 5000000


namespace ZF
variable (h : ZF z w)
include h

theorem point845 (ff : fn F (members C) (cut z w)) (xC : e x C) :
    G F x (mass h F x).val := by
  obtain ⟨v,mv⟩ := ff.val xC
  have u : ∃ t : Mass h, G F x t.val := ⟨⟨v,(ff.typed mv).2⟩,mv⟩
  unfold mass
  rw [dite_eq_left u]
  exact u.choose_spec

theorem scale845 (lm : law z w (allY X) m) (t : Mass h) :
    ∃ n, law z w (allY X) n ∧ ∀ a, sub a X → mass h n a = mass h m a * t := by
  have : Nonempty V := ⟨z⟩
  apply h.existsLaw X (fun a v => ∃ r, G m a r ∧ times845 z w r t.val v) (by fm)
    (fun a => mass h m a * t)
  · intro a ax v
    constructor
    · rintro ⟨r,g,p⟩
      rw [← h.valMass lm g] at p
      exact (Mass.timesIff _ _).mp p
    · rintro rfl
      exact ⟨_,h.atMass lm ax,(Mass.timesIff _ _).mpr rfl⟩
  · rw [h.massZero lm,Mass.prodComm,Mass.prodZero]
  · intro a b c ax bx cx dj un
    rw [← Mass.prodAdd,h.massSplit lm ax bx cx dj un]
  intro f a ff ua gr ax r bd
  apply h.compareCuts (mass h m a * t).ok r.ok
  intro p e
  obtain ⟨s,d,sa,dt,l⟩ := (Mass.readProd _ _ _).mp e
  obtain ⟨u,hu,op⟩ := sa
  obtain ⟨i,b,v,ib,bv,uv⟩ := (lm.2.2.2 _ _ _ ff ua (h.atMass lm ax) gr u).mp hu
  rw [← h.valMass lm bv] at uv
  exact G.liftSub (bd i b ib) ((Mass.readProd _ _ _).mpr ⟨s,d,⟨u,uv,op⟩,dt,l⟩)

theorem glue845 (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (lm : law z w (allY C) m) (ln : law z w (allY C) n) :
    ∃ p A, law z w (allY C) p ∧ leM m p ∧ leM n p ∧ ∀ b, sub b C →
      mass h p b = mass h m (h.meetSet b A) + mass h n (h.remove b A) := by
  obtain ⟨q,fq,pq⟩ := h.idGraph (Y := members C) (.ofSet C) (fun _ t => t)
  obtain ⟨A,ac,pa⟩ := h.rawDensityHahn ad cantor fq.1 lm ln
  have pre {b : V} (bc : sub b C) : inverseImage q b b := by
    intro x
    exact ⟨fun xb => ⟨x,(pq _ _).mpr ⟨bc _ xb,rfl⟩,xb⟩,
      fun ⟨_,xy,yb⟩ => ((pq _ _).mp xy).2.symm ▸ yb⟩
  obtain ⟨u,lu,pu⟩ := h.restrictLaw lm ac
  obtain ⟨v,lv,pv⟩ := h.restrictLaw ln (h.remSub C A)
  obtain ⟨p,lp,pp⟩ := h.sumLaw lu lv
  have eq (b : V) (bc : sub b C) :
      mass h p b = mass h m (h.meetSet b A) + mass h n (h.remove b A) := by
    have er : h.meetSet b (h.remove C A) = h.remove b A := by
      apply h.ext
      intro x
      have := bc x
      rw [h.meetDef,h.remDef,h.remDef]; tauto
    rw [pp b bc,pu b bc,pv b bc,er]
  refine ⟨p,A,lp,(h.massLe lm lp).mpr ?_,(h.massLe ln lp).mpr ?_,eq⟩
  · intro b bc
    have dc := (h.remSub b A).trans bc
    rw [eq b bc,← h.cutAlong lm bc A]
    exact add_le_add le_rfl ((pa _ _ dc (pre dc)).2 fun x xd => ((h.remDef b A x).mp xd).2)
  intro b bc
  have dc := (h.meetLeft b A).trans bc
  rw [eq b bc,← h.cutAlong ln bc A]
  exact add_le_add ((pa _ _ dc (pre dc)).1 (h.meetRight b A)) le_rfl

end ZF
end
end IU842
