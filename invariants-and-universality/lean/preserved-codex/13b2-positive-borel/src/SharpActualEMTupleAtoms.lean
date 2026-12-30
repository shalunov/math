import SharpActualEMOffTail
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ W i n s t a b x y u v : V.obj} {P : V.obj → Prop}

/-- Totality on the index set suffices. There is no bound on its size
or on the number of indices used by either assignment. -/
theorem sharp_actual_em_tuple_pair (og : V.Ordinal γ) (ag : V.sub A γ)
    (ord : ∀ x, P x → V.Ordinal x ∧ V.mem γ x) (pi : P i)
    (cmp : ∀ k l, V.mem k n → V.mem l n → k = l ∨ V.mem k l ∨ V.mem l k)
    (ls : sharpEMFrameLater V W P i n s) (lt : sharpEMFrameLater V W P i n t)
    (xy : sharpEMFrameVaries V A i n s t x y) (uv : sharpEMFrameVaries V A i n s t u v) :
    (x = u ↔ y = v) ∧ (V.mem x u ↔ V.mem y v) := by
  have oi := (ord _ pi).1
  have apart {z q : V.obj} (fix : z = A ∨ V.mem z i) (pq : P q) (high : ¬ V.mem q i) :
      z ≠ q ∧ ¬ V.mem q z := by
    rcases fix with rfl|zi
    · have gq := (ord _ pq).2
      exact ⟨fun e => IU16410.not_self V _ (ag _ (e.symm ▸ gq)),
        fun qz => IU16410.not_self V _ (og.1 _ (ag _ qz) _ gq)⟩
    · exact ⟨fun e => high (e ▸ zi),fun qz => high (oi.1 _ zi _ qz)⟩
  have cross {z k : V.obj} (fix : z = A ∨ V.mem z i) (kn : V.mem k n) :
      (z ≠ V.app s k ∧ ¬ V.mem (V.app s k) z) ∧
      (z ≠ V.app t k ∧ ¬ V.mem (V.app t k) z) ∧ (V.mem z (V.app s k) ↔ V.mem z (V.app t k)) := by
    obtain ⟨ps,hs⟩ := ls.2.1 k kn
    obtain ⟨pt,ht⟩ := lt.2.1 k kn
    refine ⟨apart fix ps hs,apart fix pt ht,?_⟩
    rcases fix with rfl|zi
    · exact sharp_actual_em_frame_mark_member og ag (ord _ ps).1 (ord _ ps).2
        (ord _ pt).1 (ord _ pt).2
    · have below {q} (pq : P q) (high : ¬ V.mem q i) : V.mem z q := by
        rcases sharp_actual_em_receiver_compare oi (ord _ pq).1 with rfl|iq|qi
        · exact zi
        · exact (ord _ pq).1.1 _ iq _ zi
        · exact (high qi).elim
      exact iff_of_true (below ps hs) (below pt ht)
  rcases xy with ⟨rfl,fx⟩|⟨k,kn,rfl,rfl⟩
  · rcases uv with ⟨rfl,_⟩|⟨l,ln,rfl,rfl⟩
    · exact ⟨Iff.rfl,Iff.rfl⟩
    · obtain ⟨lft,rgt,mem⟩ := cross fx ln
      exact ⟨iff_of_false lft.1 rgt.1,mem⟩
  · rcases uv with ⟨rfl,fu⟩|⟨l,ln,rfl,rfl⟩
    · obtain ⟨lft,rgt,_⟩ := cross fu kn
      exact ⟨iff_of_false (Ne.symm lft.1) (Ne.symm rgt.1),iff_of_false lft.2 rgt.2⟩
    · have strict {p q : V.obj} (op : V.Ordinal p) (qp : V.mem q p) :
          p ≠ q ∧ ¬ V.mem p q :=
        ⟨fun e => IU16410.not_self V _ (e ▸ qp),
          fun pq => IU16410.not_self V _ (op.1 _ qp _ pq)⟩
      rcases cmp k l kn ln with rfl|kl|lk
      · exact ⟨iff_of_true rfl rfl,iff_of_false (IU16410.not_self V _) (IU16410.not_self V _)⟩
      · have sk := ls.2.2 _ _ kn ln kl
        have tk := lt.2.2 _ _ kn ln kl
        exact ⟨iff_of_false (fun e => IU16410.not_self V _ (e ▸ sk))
          (fun e => IU16410.not_self V _ (e ▸ tk)),iff_of_true sk tk⟩
      · have ss := strict (ord _ (ls.2.1 _ kn).1).1 (ls.2.2 _ _ ln kn lk)
        have st := strict (ord _ (lt.2.1 _ kn).1).1 (lt.2.2 _ _ ln kn lk)
        exact ⟨iff_of_false ss.1 st.1,iff_of_false ss.2 st.2⟩

/-- The atomic diagram, including membership in the fixed mark, is
preserved on tuples of arbitrary internal ordinal length. -/
theorem sharp_actual_em_tuple_atoms (og : V.Ordinal γ) (ag : V.sub A γ)
    (ord : ∀ x, P x → V.Ordinal x ∧ V.mem γ x) (pi : P i) (on : V.Ordinal n)
    (ls : sharpEMFrameLater V W P i n s) (lt : sharpEMFrameLater V W P i n t)
    (mv : ∀ h, V.mem h V.omega → sharpEMFrameVaries V A i n s t (V.app a h) (V.app b h)) :
    ∀ h l, V.mem h V.omega → V.mem l V.omega →
      (V.app a h = V.app a l ↔ V.app b h = V.app b l) ∧
      (V.mem (V.app a h) (V.app a l) ↔ V.mem (V.app b h) (V.app b l)) ∧
      (V.mem (V.app a h) A ↔ V.mem (V.app b h) A) := by
  intro h l hw lw
  have pair := sharp_actual_em_tuple_pair og ag ord pi on.2.2 ls lt (mv _ hw) (mv _ lw)
  have fixed : sharpEMFrameVaries V A i n s t A A := .inl ⟨rfl,.inl rfl⟩
  exact ⟨pair.1,pair.2,(sharp_actual_em_tuple_pair og ag ord pi on.2.2 ls lt
    (mv _ hw) fixed).2⟩

end IU13B2.Dyadic.InternalTree.Loom
