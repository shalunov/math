import ICSeparate
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A B C X Y L K M R : V}

noncomputable section
namespace ZF
variable (h : ZF z w)
include h

theorem nearCompact (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (lm : law z w (allY C) m) (ax : sub a C) (ε : Mass h) (pos : 0 < ε) :
    ∃ K, compact w C K ∧ sub K a ∧ mass h m a < mass h m K + ε := by
  by_contra no
  have le : mass h m a + ε ≤ mass h m a := by
    apply h.compareCuts (mass h m a + ε).ok (mass h m a).ok
    intro p t
    obtain ⟨u,v,ua,ve,lt⟩ := h.budgetSplit (mass h m a).ok ε.ok (Mass.sum _ _) p t
    have ex : ∃ K, compact w C K ∧ sub K a ∧ permits (mass h m K).val u := by
      rcases ua with nu | ⟨x,xa,o⟩
      · exact ⟨z,h.emptyCompact C,fun i e => (h.empty i e).elim,.inl nu⟩
      · obtain ⟨K,s,k,ka,ks,xs⟩ := h.allRegular ad cantor lm (h.atMass lm ax) x xa
        rw [← h.valMass lm ks] at xs
        exact ⟨K,k,ka,.inr ⟨x,xs,o⟩⟩
    obtain ⟨K,k,ka,ku⟩ := ex
    have le : mass h m K + ε ≤ mass h m a := le_of_not_gt (fun v => no ⟨K,k,ka,v⟩)
    exact G.liftSub le (h.budgetBound (mass h m K).ok ε.ok (Mass.sum _ _) ku ve lt)
  exact (lt_add_of_pos_right _ pos).not_ge le

theorem compactAvoidance (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (fq : fn q (members C) (members Y))
    (τ : V) (pt : prob z w (allY Y) Y τ)
    (sing : ∀ m, rep z w C Y q m → leM m τ → G m Y z)
    (ρ ε : V) (pr : prob z w (bor w C) C ρ) (ce : cut z w ε) (ne : ε ≠ z) :
    ∃ k a r s u, compact w C k ∧ G ρ k r ∧ plus z w r ε s ∧ one z w u ∧ sub u s ∧ u ≠ s ∧
      (∀ y, e y a ↔ ∃ x, e x k ∧ G q x y) ∧ G τ a z := by
  obtain ⟨M,cM⟩ := h.completedLaw ad cantor pr.1
  obtain ⟨m,⟨lm,lt⟩,_⟩ := h.pushExists fq cM.1
  have rm := (h.rep_iff_lifted ad cantor fq).mpr ⟨lm,M,lt⟩
  have eq (b : V) (bb : bor w C b) : mass h M b = mass h ρ b :=
    Mass.ext (h.valMass cM.1 (h.completionBorel pr.1 cM (h.atMass pr.1 bb)))
  have unit : mass h m Y = 1 := by
    rw [← (h.liftedIff fq lm cM.1).mp lt Y C (.refl _) (invFull fq),
      eq C (h.borelField C).full,h.massOne pr]
  obtain ⟨A,ay,ma,ta⟩ := h.singularSeparation ad cantor fq rm unit pt.1 sing
  obtain ⟨B,ab⟩ := h.inverseExists fq A
  let d : Mass h := ⟨ε,ce⟩
  have pos : 0 < d := lt_of_le_of_ne d.nn fun u => ne (congrArg Mass.val u.symm)
  obtain ⟨K,k,kb,le⟩ := h.nearCompact ad cantor cM.1 (invSub fq ab) d pos
  rw [(h.liftedIff fq lm cM.1).mp lt _ _ ay ab,ma,eq K (h.compactBorel k)] at le
  obtain ⟨a,im,_⟩ := h.imageExists fq K
  have aa : sub a A := by
    intro y ya
    obtain ⟨x,xk,xy⟩ := (im y).mp ya
    obtain ⟨v,xv,va⟩ := (ab x).mp (kb _ xk)
    exact fq.unique xv xy (fq.typed xy).1 ▸ va
  have zt := h.massMono pt.1 aa ay
  rw [ta] at zt
  have g := h.atMass pt.1 (aa.trans ay)
  rw [le_antisymm zt (Mass.nn _)] at g
  exact ⟨K,a,_,_,_,k,h.atMass pr.1 (h.compactBorel k),Mass.sum _ d,
    Mass.isOne (h := h),le.le,fun t => le.ne (Mass.ext t),im,g⟩
end ZF
end
end IU842
