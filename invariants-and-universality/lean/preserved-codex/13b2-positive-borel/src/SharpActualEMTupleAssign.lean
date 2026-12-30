import SharpActualEMFrameAtoms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B γ i n s t z U a b d : V.obj} {J : V.obj → Prop}

theorem sharp_actual_em_tuple_refl (_am : V.Map a V.omega U)
    (ab : ∀ h, V.mem h V.omega → sharpEMFrameVaries V B i n s t (V.app a h) (V.app b h)) :
    ∀ h, V.mem h V.omega → sharpEMFrameVaries V B i n s s (V.app a h) (V.app a h) := by
  intro h hw
  rcases ab h hw with ⟨_,fixed⟩|⟨k,kn,ka,_⟩
  · exact .inl ⟨rfl,fixed⟩
  · exact .inr ⟨k,kn,ka,ka⟩

theorem sharp_actual_em_tuple_symm
    (ab : ∀ h, V.mem h V.omega → sharpEMFrameVaries V B i n s t (V.app a h) (V.app b h)) :
    ∀ h, V.mem h V.omega → sharpEMFrameVaries V B i n t s (V.app b h) (V.app a h) := by
  intro h hw
  rcases ab h hw with ⟨e,fixed⟩|⟨k,kn,ka,kb⟩
  · exact .inl ⟨e.symm,e ▸ fixed⟩
  · exact .inr ⟨k,kn,kb,ka⟩

theorem sharp_actual_em_tuple_same (am : V.Map a V.omega U) (bm : V.Map b V.omega U)
    (ab : ∀ h, V.mem h V.omega → sharpEMFrameVaries V B i n s s (V.app a h) (V.app b h)) :
    a = b := by
  have eq (h : V.obj) (hw : V.mem h V.omega) : V.app a h = V.app b h := by
    rcases ab h hw with ⟨e,_⟩|⟨_,_,ka,kb⟩
    · exact e
    · exact ka.symm.trans kb
  apply V.laws.ext
  intro p
  constructor
  · intro pa
    obtain ⟨h,hw,rfl⟩ := am.1 _ pa
    rw [eq _ hw]
    exact (bm.2 _ hw).2
  · intro pb
    obtain ⟨h,hw,rfl⟩ := bm.1 _ pb
    rw [← eq _ hw]
    exact (am.2 _ hw).2

/-- A third tuple gives a common value by retaining a fixed parameter
or reading the very same internal index. -/
theorem sharp_actual_em_tuple_slot {x y : V.obj}
    (lz : sharpEMFrameLater V U J i n z) (xu : V.mem x U)
    (xy : sharpEMFrameVaries V B i n s t x y) :
    ∃ u, V.mem u U ∧ sharpEMFrameVaries V B i n s z x u ∧ sharpEMFrameVaries V B i n t z y u := by
  rcases xy with ⟨rfl,fixed⟩|⟨k,kn,sx,ty⟩
  · exact ⟨_,xu,.inl ⟨rfl,fixed⟩,.inl ⟨rfl,fixed⟩⟩
  · exact ⟨_,(lz.1.2 k kn).1,.inr ⟨k,kn,sx,rfl⟩,.inr ⟨k,kn,ty,rfl⟩⟩

/-- The two substitutions from a common assignment agree on the
corresponding positions of the target tuples. -/
theorem sharp_actual_em_tuple_chain (og : V.Ordinal γ) (bg : V.sub B γ)
    (om : ∀ x, J x → V.Ordinal x ∧ V.mem γ x) (ji : J i) (nw : V.mem n V.omega)
    (ls : sharpEMFrameLater V U J i n s) (_lt : sharpEMFrameLater V U J i n t)
    (lz : sharpEMFrameLater V U J i n z)
    (am : V.Map a V.omega U) (_bm : V.Map b V.omega U) (_dm : V.Map d V.omega U)
    (ab : ∀ h, V.mem h V.omega → sharpEMFrameVaries V B i n s t (V.app a h) (V.app b h))
    (ad : ∀ h, V.mem h V.omega → sharpEMFrameVaries V B i n s z (V.app a h) (V.app d h)) :
    ∀ h, V.mem h V.omega → sharpEMFrameVaries V B i n t z (V.app b h) (V.app d h) := by
  intro h hw
  obtain ⟨u,_,au,bu⟩ := sharp_actual_em_tuple_slot lz (am.2 _ hw).1 (ab _ hw)
  have eq := (sharp_actual_em_frame_slot_pair og bg om ji nw ls lz au (ad _ hw)).1.mp rfl
  exact eq ▸ bu

/-- The graph is one internal assignment on the entire model omega.
Separation names only set parameters, and uniqueness follows from the
equality part of the atomic diagram for the source and third tuple. -/
theorem sharp_actual_em_tuple_assign (og : V.Ordinal γ) (bg : V.sub B γ)
    (om : ∀ x, J x → V.Ordinal x ∧ V.mem γ x) (ji : J i) (nw : V.mem n V.omega)
    (ls : sharpEMFrameLater V U J i n s) (lt : sharpEMFrameLater V U J i n t)
    (lz : sharpEMFrameLater V U J i n z)
    (am : V.Map a V.omega U) (bm : V.Map b V.omega U)
    (ab : ∀ h, V.mem h V.omega → sharpEMFrameVaries V B i n s t (V.app a h) (V.app b h)) :
    ∃ d, V.Map d V.omega U ∧
      (∀ h, V.mem h V.omega → sharpEMFrameVaries V B i n s z (V.app a h) (V.app d h)) ∧
      ∀ h, V.mem h V.omega → sharpEMFrameVaries V B i n t z (V.app b h) (V.app d h) := by
  obtain ⟨d,r⟩ := V.relate V.omega U (push a (push B (push i (push n (push s (V.env z))))))
    (fun v => ∃ x, V.atPair (v 2) (v 0) x ∧
      ((x = v 1 ∧ (x = v 3 ∨ V.mem x (v 4))) ∨
        ∃ k, V.mem k (v 5) ∧ V.atPair (v 6) k x ∧ V.atPair (v 7) k (v 1))) (by int16410)
  have test : V.Rel V.omega U d (fun h u => sharpEMFrameVaries V B i n s z (V.app a h) u) := by
    refine ⟨r.1,fun h u hw uu => (r.2 _ _ hw uu).trans ?_⟩
    change (∃ x, V.atPair a h x ∧ ((x = u ∧ (x = B ∨ V.mem x i)) ∨
      ∃ k, V.mem k n ∧ V.atPair s k x ∧ V.atPair z k u)) ↔ _
    constructor
    · rintro ⟨x,hx,hvar⟩
      rw [map_at am hx]
      rcases hvar with fixed|⟨k,kn,kx,ku⟩
      · exact .inl fixed
      · exact .inr ⟨k,kn,map_at ls.1 kx,map_at lz.1 ku⟩
    · intro hvar
      refine ⟨_,(am.2 _ hw).2,?_⟩
      rcases hvar with fixed|⟨k,kn,kx,ku⟩
      · exact .inl fixed
      · exact .inr ⟨k,kn,kx ▸ (ls.1.2 _ kn).2,ku ▸ (lz.1.2 _ kn).2⟩
  obtain ⟨dm,ad⟩ := test.map (fun h hw => by
    obtain ⟨u,uu,au,_⟩ := sharp_actual_em_tuple_slot lz (am.2 _ hw).1 (ab _ hw)
    exact ⟨u,uu,au,fun _ _ av =>
      (sharp_actual_em_frame_slot_pair og bg om ji nw ls lz av au).1.mp rfl⟩)
  exact ⟨d,dm,ad,sharp_actual_em_tuple_chain og bg om ji nw ls lt lz am bm dm ab ad⟩

end IU13B2.Dyadic.InternalTree.Loom
