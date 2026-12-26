import IU845LevelLimits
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

theorem weightedLimit845 (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (pm : prob z w (allY C) C m) (ff : climbs845 h C f F) (fu : unit845 h C F)
    (np : weighted845 z w C m F p) (r : Mass h)
    (ub : ∀ i a n, G f i a → weighted845 z w C m a n → mass h n C ≤ r) :
    mass h p C ≤ r := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨B,b⟩ := h.repl w (fun i n => ∃ a, G f i a ∧ weighted845 z w C m a n) (by fm)
    (by
      intro i ni
      obtain ⟨a,ia⟩ := ff.1.val ni
      have fa := (ff.1.typed ia).2
      obtain ⟨n,wn⟩ := h.weight845 ad cantor pm.1 fa
      refine ⟨n,⟨a,ia,wn⟩,?_⟩
      rintro q ⟨a',ia',wq⟩
      rw [ff.1.unique ia' ia ni] at wq
      exact h.weightedEq845 pm fa wq wn)
  have lb (n : V) (nb : e n B) : law z w (allY C) n := by
    obtain ⟨_,_,_,_,wn⟩ := (b _).mp nb
    exact wn.1
  have bound (n : V) (nb : e n B) : mass h n C ≤ r := by
    obtain ⟨_,_,_,ia,wn⟩ := (b _).mp nb
    exact ub _ _ _ ia wn
  have ne : ∃ n, e n B := by
    obtain ⟨a,ia⟩ := ff.1.val h.2.1.1
    obtain ⟨n,wn⟩ := h.weight845 ad cantor pm.1 (ff.1.typed ia).2
    exact ⟨n,(b _).mpr ⟨z,h.2.1.1,a,ia,wn⟩⟩
  have dir (u v : V) (bu : e u B) (bv : e v B) : ∃ n, e n B ∧ leM u n ∧ leM v n := by
    obtain ⟨i,ni,a,ia,wu⟩ := (b _).mp bu
    obtain ⟨j,nj,d,jd,wv⟩ := (b _).mp bv
    have fa := (ff.1.typed ia).2
    have fd := (ff.1.typed jd).2
    have id' {a : V} (la : law z w (allY C) a) : leM a a :=
      (h.massLe la la).mpr fun _ _ => le_rfl
    rcases h.tri ni nj with ij|ij|ij
    · exact ⟨v,bv,h.weightedLe845 pm fa fd wu wv (ff.2.1 _ _ _ _ ij ia jd),id' wv.1⟩
    · subst j
      rw [ff.1.unique jd ia ni] at wv
      rw [h.weightedEq845 pm fa wu wv]
      exact ⟨v,bv,id' wv.1,id' wv.1⟩
    exact ⟨u,bu,id' wu.1,h.weightedLe845 pm fd fa wv wu (ff.2.1 _ _ _ _ ij jd ia)⟩
  obtain ⟨n,ln,sn⟩ := h.supLaws lb r bound ne dir
  have wn : weighted845 z w C m F n := by
    refine ⟨ln,(h.upEq845 pm.1 fu.1 ln).mpr ?_,(h.downEq845 pm.1 fu.1 ln).mpr ?_⟩
    · intro A ac t bd
      apply h.supLe lb _ _ (sn _ _ (h.atMass ln ac))
      intro q qb
      obtain ⟨i,_,a,ia,wq⟩ := (b _).mp qb
      exact (h.upEq845 pm.1 (ff.1.typed ia).2.1 wq.1).mp wq.2.1 A ac t fun x xa =>
        (ff.2.2.1 i a ia x (ac _ xa)).trans (bd x xa)
    intro A ac t bd
    apply h.level845 pm.1 ff ac t bd
    intro i a ia d da u du
    have fa := (ff.1.typed ia).2
    obtain ⟨q,wq⟩ := h.weight845 ad cantor pm.1 fa
    have qb := (b q).mpr ⟨i,(ff.1.typed ia).1,a,ia,wq⟩
    have le := (h.downEq845 pm.1 fa.1 wq.1).mp wq.2.2 d (da.trans ac) u du
    exact le.trans ((h.massMono wq.1 da ac).trans (h.leSup wq.1 qb ac _ (sn _ _ (h.atMass ln ac))))
  rw [h.weightedEq845 pm fu np wn]
  exact h.supLe lb _ _ (sn _ _ (h.atMass ln (sub.refl _))) bound

end ZF
end
end IU842
