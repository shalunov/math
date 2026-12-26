import IU845Bands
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

theorem bandsTwo845 (pm : prob z w (allY C) C m) (ff : unit845 h C F) (fg : unit845 h C g)
    (lp : law z w (allY C) p) (lq : law z w (allY C) q) (ac : sub A C)
    (loc : ∀ b, sub b A → ∀ t u i j : Mass h,
      (∀ x, e x b → t ≤ mass h F x ∧ mass h F x ≤ t + i) →
      (∀ x, e x b → u ≤ mass h g x ∧ mass h g x ≤ u + j) →
      mass h p b ≤ mass h q b + mass h m b * (i+j)) : mass h p A ≤ mass h q A := by
  apply NN.squeeze
  intro i
  apply NN.squeeze
  intro j
  obtain ⟨r,lr,sr⟩ := h.scale845 pm.1 (i.fee+j.fee)
  obtain ⟨n,ln,sn⟩ := h.sumLaw lq lr
  have a : mass h m A ≤ 1 := (h.massMono pm.1 ac (.refl _)).trans (h.massOne pm).le
  refine le_trans (b := mass h n A) ?_ ?_
  · apply h.bands845 ff lp ln ac i
    intro b ba t bt
    apply h.bands845 fg lp ln (ba.trans ac) j
    intro d db u du
    have dc := db.trans (ba.trans ac)
    rw [sn d dc,sr d dc]
    exact loc d (db.trans ba) t u _ _ (fun x xd => bt x (db _ xd)) du
  rw [sn A ac,sr A ac,add_assoc]
  apply add_le_add le_rfl
  simpa only [Mass.prodComm (1 : Mass h),Mass.prodOne] using
    Mass.prodLe a (le_refl (i.fee+j.fee))

theorem weightedLe845 (pm : prob z w (allY C) C m) (ff : unit845 h C F)
    (fg : unit845 h C g) (np : weighted845 z w C m F p) (nq : weighted845 z w C m g q)
    (le : ∀ x, e x C → mass h F x ≤ mass h g x) : leM p q := by
  apply (h.massLe np.1 nq.1).mpr
  intro A ac
  apply h.bandsTwo845 pm ff ff np.1 nq.1 ac
  intro b ba t u i j bt _
  have bc := ba.trans ac
  have hi := (h.upEq845 pm.1 ff.1 np.1).mp np.2.1 b bc (t+i) fun x xb => (bt x xb).2
  have lo := (h.downEq845 pm.1 fg.1 nq.1).mp nq.2.2 b bc t fun x xb =>
    (bt x xb).1.trans (le x (bc x xb))
  rw [Mass.prodRight] at hi
  exact hi.trans (add_le_add lo (Mass.prodLe le_rfl (le_add_of_nonneg_right (Mass.nn _))))

theorem weightedEq845 (pm : prob z w (allY C) C m) (ff : unit845 h C F)
    (np : weighted845 z w C m F p) (nq : weighted845 z w C m F q) : p = q := by
  apply h.lawEq np.1 nq.1
  intro a ac
  exact le_antisymm ((h.massLe np.1 nq.1).mp
    (h.weightedLe845 pm ff ff np nq fun _ _ => le_rfl) a ac)
    ((h.massLe nq.1 np.1).mp (h.weightedLe845 pm ff ff nq np fun _ _ => le_rfl) a ac)

theorem weightedSum845 (pm : prob z w (allY C) C m) (ff : unit845 h C F)
    (fg : unit845 h C g) (fk : unit845 h C K) (np : weighted845 z w C m F p)
    (nq : weighted845 z w C m g q) (nr : weighted845 z w C m K r)
    (sum : ∀ x, e x C → mass h F x + mass h g x = mass h K x) (ac : sub A C) :
    mass h p A + mass h q A = mass h r A := by
  obtain ⟨n,ln,sn⟩ := h.sumLaw np.1 nq.1
  have est (b : V) (ba : sub b A) (t u i j : Mass h)
      (bt : ∀ x, e x b → t ≤ mass h F x ∧ mass h F x ≤ t+i)
      (bu : ∀ x, e x b → u ≤ mass h g x ∧ mass h g x ≤ u+j) :
      mass h n b ≤ mass h r b + mass h m b * (i+j) ∧
      mass h r b ≤ mass h n b + mass h m b * (i+j) := by
    have bc := ba.trans ac
    have lp := (h.downEq845 pm.1 ff.1 np.1).mp np.2.2 b bc t fun x xb => (bt x xb).1
    have lq := (h.downEq845 pm.1 fg.1 nq.1).mp nq.2.2 b bc u fun x xb => (bu x xb).1
    have hp := (h.upEq845 pm.1 ff.1 np.1).mp np.2.1 b bc (t+i) fun x xb => (bt x xb).2
    have hq := (h.upEq845 pm.1 fg.1 nq.1).mp nq.2.1 b bc (u+j) fun x xb => (bu x xb).2
    have lr := (h.downEq845 pm.1 fk.1 nr.1).mp nr.2.2 b bc (t+u) fun x xb =>
      (add_le_add (bt x xb).1 (bu x xb).1).trans (sum x (bc x xb)).le
    have hr := (h.upEq845 pm.1 fk.1 nr.1).mp nr.2.1 b bc (t+i+(u+j)) fun x xb =>
      (sum x (bc x xb)).ge.trans (add_le_add (bt x xb).2 (bu x xb).2)
    have l := add_le_add lp lq
    have u' := add_le_add hp hq
    rw [← Mass.prodRight] at l u'
    rw [add_add_add_comm t i u j,Mass.prodRight (t+u)] at hr u'
    rw [sn b bc]
    exact ⟨u'.trans (add_le_add lr le_rfl),hr.trans (add_le_add l le_rfl)⟩
  rw [← sn A ac]
  exact le_antisymm (h.bandsTwo845 pm ff fg ln nr.1 ac fun a b c d e f g i =>
    (est a b c d e f g i).1) (h.bandsTwo845 pm ff fg nr.1 ln ac fun a b c d e f g i =>
    (est a b c d e f g i).2)

end ZF
end
end IU842
