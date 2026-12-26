import ICIncreasing
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A B C X Y L K M R : V}

variable {κ D P T U W : V}
noncomputable section
namespace ZF
variable (h : ZF z w)
include h

theorem supAddLe (lb : ∀ m, e m B → law z w (allY X) m)
    (ne : ∃ m, e m B) (s u v : Mass h) (p : supValues B a s.val)
    (bd : ∀ m, e m B → mass h m a + u ≤ v) : s + u ≤ v := by
  apply h.compareCuts (s+u).ok v.ok
  intro t tv
  obtain ⟨i,j,is',ju,lt⟩ := h.budgetSplit s.ok u.ok (Mass.sum _ _) t tv
  have ex : ∃ m, e m B ∧ permits (mass h m a).val i := by
    rcases is' with e'|⟨x,xs,ox⟩
    · obtain ⟨m,mb⟩ := ne
      exact ⟨m,mb,.inl e'⟩
    · obtain ⟨m,r,mb,ar,xr⟩ := (p _).mp xs
      rw [← h.valMass (lb _ mb) ar] at xr
      exact ⟨m,mb,.inr ⟨x,xr,ox⟩⟩
  obtain ⟨m,mb,t'⟩ := ex
  exact G.liftSub (bd m mb) (h.budgetBound (mass h m a).ok u.ok (Mass.sum _ _) t' ju lt)

theorem sliceOutside (ok : fits z w C q κ L) (lM : law z w (allY C) M)
    (lR : law z w (allY C) R) (s : sliced z w L M A R) (bc : sub b C) :
    mass h R (h.remove b A) = mass h L (h.remove b A) := by
  have eq : h.meetSet (h.remove b A) A = z := by
    apply h.ext
    intro i
    rw [h.meetDef,h.remDef]
    exact iff_of_false (fun u => u.1.2 u.2) (h.empty _)
  rw [(h.sliceIff ok.1 lM lR).mp s _ ((h.remSub _ _).trans bc),eq,h.massZero lM,add_zero]

theorem sliceInside (lL : law z w (allY C) L) (lM : law z w (allY C) M)
    (lR : law z w (allY C) R) (s : sliced z w L M A R) (bc : sub b C) :
    mass h R (h.meetSet b A) = mass h L (h.meetSet b A) + mass h M (h.meetSet b A) := by
  have eq : h.meetSet (h.meetSet b A) A = h.meetSet b A := by
    apply h.ext
    intro i
    rw [h.meetDef]
    exact and_iff_left_of_imp (h.meetRight _ _ i)
  rw [(h.sliceIff lL lM lR).mp s _ ((h.meetLeft _ _).trans bc),eq]

theorem subMassBound (lm : law z w (allY C) m) (ln : law z w (allY C) n)
    (le : ∀ t, sub t C → mass h m t ≤ mass h n t)
    (ac : sub a C) (ba : sub b a) (bd : mass h n a ≤ mass h m a) :
    mass h n b ≤ mass h m b := by
  rw [← h.cutAlong lm ac b,← h.cutAlong ln ac b,h.meetFull ba] at bd
  exact le_of_add_le_add_right (le_trans
    (add_le_add le_rfl (le _ ((h.remSub _ _).trans ac))) bd)

theorem rawDensityHahn (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (fq : fn q (members C) (members Y)) (lt : law z w (allY C) T)
    (lu : law z w (allY C) U) :
    ∃ a, sub a Y ∧ ∀ b B, sub b Y → inverseImage q b B →
      (sub b a → mass h U B ≤ mass h T B) ∧ (disjoint a b → mass h T B ≤ mass h U B) := by
  obtain ⟨t,⟨l,tT⟩,_⟩ := h.pushExists fq lt
  obtain ⟨u,⟨n,uU⟩,_⟩ := h.pushExists fq lu
  have r := (h.rep_iff_lifted ad cantor fq).mpr ⟨l,T,tT⟩
  obtain ⟨a,p⟩ := h.hahnExists ad cantor fq r n
  refine ⟨a,p.1,?_⟩
  intro b B by' ib
  rw [(h.liftedIff fq l lt).mp tT _ _ by' ib,(h.liftedIff fq n lu).mp uU _ _ by' ib]
  exact p.2 _ _ _ (h.atMass l by') (h.atMass n by')
end ZF
end
end IU842
