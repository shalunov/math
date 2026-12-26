import ICAvoid
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A B C X Y L K M R : V}
noncomputable section
namespace ZF
variable (h : ZF z w)
include h

theorem namedCuts : named (cut z w) := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨B,b⟩ := h.product w w
  obtain ⟨P,p⟩ := h.pow B
  obtain ⟨D,d⟩ := h.sep P (cut z w) (by fm)
  refine ⟨D,fun t => (d _).trans (and_iff_right_of_imp ?_)⟩
  intro ct
  apply (p _).mpr
  intro i it
  obtain ⟨x,y,nx,ny,o⟩ := ct.1 i it
  exact (b _).mpr ⟨x,y,nx,ny.1,o⟩

theorem namedLaws (X : V) : named (law z w (allY X)) := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨F,f⟩ := h.functionsNamed (X := allY X) (h.pow X) h.namedCuts
  obtain ⟨D,d⟩ := h.sep F (law z w (allY X)) (by fm)
  exact ⟨D,fun m => (d _).trans (and_iff_right_of_imp (fun lm => (f _).mpr lm.1))⟩

theorem nullLaw (X : V) : ∃ m, law z w (allY X) m ∧ ∀ a, sub a X → mass h m a = 0 := by
  have : Nonempty V := ⟨z⟩
  exact h.existsLaw X (fun _ t => t = z) (by fm) (fun _ => 0)
    (fun _ _ _ => Iff.rfl) rfl (fun _ _ _ _ _ _ _ _ => zero_add _) (fun _ _ _ _ _ _ _ _ => Mass.nn _)

theorem sumLaw (lm : law z w (allY X) m) (ln : law z w (allY X) n) :
    ∃ p, law z w (allY X) p ∧ ∀ a, sub a X → mass h p a = mass h m a + mass h n a := by
  have : Nonempty V := ⟨z⟩
  apply h.existsLaw X (fun a r => ∃ s t, G m a s ∧ G n a t ∧ plus z w s t r) (by fm)
    (fun a => mass h m a + mass h n a)
  · intro a ax r
    constructor
    · rintro ⟨s,t,ms,nt,u⟩
      rw [← h.valMass lm ms,← h.valMass ln nt] at u
      exact h.plusUnique u (Mass.sum _ _)
    · rintro rfl
      exact ⟨_,_,h.atMass lm ax,h.atMass ln ax,Mass.sum _ _⟩
  · rw [h.massZero lm,h.massZero ln,zero_add]
  · intro a b c ax bx cx dj un
    rw [← h.massSplit lm ax bx cx dj un,← h.massSplit ln ax bx cx dj un]
    ac_rfl
  · intro f a ff ua gr ax r le
    apply h.belowLimit ln ff ua gr ax
    intro i b ib
    rw [add_comm]
    apply h.belowLimit lm ff ua gr ax
    intro j c jc
    rw [add_comm]
    rcases h.tri (ff.typed ib).1 (ff.typed jc).1 with ij|eq|ji
    · exact le_trans (add_le_add le_rfl (h.massMono ln (gr _ _ _ _ ij ib jc)
        (ff.typed jc).2)) (le _ _ jc)
    · subst j
      rw [ff.unique jc ib (ff.typed ib).1]
      exact le _ _ ib
    · exact le_trans (add_le_add (h.massMono lm (gr _ _ _ _ ji jc ib)
        (ff.typed ib).2) le_rfl) (le _ _ ib)

theorem sumRep (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (fq : fn q (members C) (members Y)) (rm : rep z w C Y q m) (rn : rep z w C Y q n) :
    ∃ p, rep z w C Y q p ∧ ∀ a, sub a Y → mass h p a = mass h m a + mass h n a := by
  obtain ⟨lm,M,lt⟩ := (h.rep_iff_lifted ad cantor fq).mp rm
  obtain ⟨ln,N',lu⟩ := (h.rep_iff_lifted ad cantor fq).mp rn
  obtain ⟨p,lp,np⟩ := h.sumLaw lm ln
  obtain ⟨P,lP,nP⟩ := h.sumLaw lt.1 lu.1
  refine ⟨p,(h.rep_iff_lifted ad cantor fq).mpr ⟨lp,P,(h.liftedIff fq lp lP).mpr ?_⟩,np⟩
  intro a b ay ab
  rw [np a ay,nP b (invSub fq ab),(h.liftedIff fq lm lt.1).mp lt _ _ ay ab,
    (h.liftedIff fq ln lu.1).mp lu _ _ ay ab]
end ZF
end
end IU842
