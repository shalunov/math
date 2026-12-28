import IU13BNativeMSCoherence

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def WordAgree (M : ZFCModel.{0}) (i a b : M.obj) :=
  ∀ d, M.mem d i → M.app a d = M.app b d

def KBLt (M : ZFCModel.{0}) (i a j b : M.obj) :=
  (M.mem j i ∧ WordAgree M j a b) ∨
  ∃ d, M.mem d i ∧ M.mem d j ∧ WordAgree M d a b ∧ M.mem (M.app a d) (M.app b d)

theorem kb_self_false {i a : M.obj} : ¬KBLt M i a i a := by
  rintro (⟨h,_⟩|⟨d,_,_,_,h⟩)
  · exact not_self M _ h
  · exact not_self M _ h

theorem kb_trans {i a j b k c D : M.obj}
    (hi : M.mem i M.omega) (hj : M.mem j M.omega) (hk : M.mem k M.omega)
    (ob : M.Ordinal D) (mc : M.Map c k D)
    (h : KBLt M i a j b) (l : KBLt M j b k c) : KBLt M i a k c := by
  have it := M.omega_ord.2.1 _ hi
  have jt := M.omega_ord.2.1 _ hj
  have kt := M.omega_ord.2.1 _ hk
  rcases h with ⟨ji,p⟩|⟨d,di,dj,p,ab⟩ <;> rcases l with ⟨kj,q⟩|⟨e,ej,ek,q,bc⟩
  · exact .inl ⟨it _ ji _ kj,fun u uk => (p _ (jt _ kj _ uk)).trans (q _ uk)⟩
  · exact .inr ⟨e,it _ ji _ ej,ek,fun u ue => (p _ (jt _ ej _ ue)).trans (q _ ue),
      (p _ ej).symm ▸ bc⟩
  · rcases (M.omega_ord.2.2 _ _ (M.omega_ord.1 _ hj _ dj) hk) with rfl|dk|kd
    · exact .inl ⟨di,fun u ud => (p _ ud).trans (q _ ud)⟩
    · exact .inr ⟨d,di,dk,fun u ud => (p _ ud).trans (q _ (kt _ dk _ ud)),(q _ dk) ▸ ab⟩
    · exact .inl ⟨it _ di _ kd,fun u uk => (p _ ((M.omega_ord.2.1 _ (M.omega_ord.1 _ hi _ di)) _ kd _ uk)).trans (q _ uk)⟩
  · rcases (M.omega_ord.2.2 _ _ (M.omega_ord.1 _ hj _ dj) (M.omega_ord.1 _ hj _ ej)) with rfl|de|ed
    · exact .inr ⟨d,di,ek,fun u ud => (p _ ud).trans (q _ ud),
        ob.2.1 _ (mc.2 _ ek).1 _ bc _ ab⟩
    · have et := M.omega_ord.2.1 _ (M.omega_ord.1 _ hj _ ej)
      exact .inr ⟨d,di,kt _ ek _ de,fun u ud => (p _ ud).trans (q _ (et _ de _ ud)),(q _ de) ▸ ab⟩
    · have dt := M.omega_ord.2.1 _ (M.omega_ord.1 _ hj _ dj)
      exact .inr ⟨e,it _ di _ ed,ek,fun u ue => (p _ (dt _ ed _ ue)).trans (q _ ue),(p _ ed).symm ▸ bc⟩

theorem first_word_mismatch {i j D a b : M.obj}
    (oi : M.isTrans i) (ma : M.Map a i D) (mb : M.Map b j D) (sub : M.sub i j) (h : ¬WordAgree M i a b) :
    ∃ d, M.mem d i ∧ WordAgree M d a b ∧ M.app a d ≠ M.app b d := by
  classical
  obtain ⟨X,s⟩ := M.cut i (push a (M.env b))
    (fun q => ∃ a b, M.atPair (q 1) (q 0) a ∧ M.atPair (q 2) (q 0) b ∧ a ≠ b)
    (by sets16410)
  change ∀ d, M.mem d X ↔ M.mem d i ∧ ∃ x y, M.atPair a d x ∧ M.atPair b d y ∧ x ≠ y at s
  have eq d : M.mem d X ↔ M.mem d i ∧ M.app a d ≠ M.app b d := by
    rw [s]
    exact ⟨fun ⟨hi,x,y,ax,by',e⟩ => ⟨hi,fun f => e ((map_at ma ax).symm.trans (f.trans (map_at mb by')))⟩,
      fun ⟨hi,e⟩ => ⟨hi,_,_,(ma.2 _ hi).2,(mb.2 _ (sub _ hi)).2,e⟩⟩
  unfold WordAgree at h
  push Not at h
  obtain ⟨d,di,h⟩ := h
  obtain ⟨c,cX,p⟩ := M.laws.foundation _ (nonempty_set ((eq _).mpr ⟨di,h⟩))
  obtain ⟨ci,ne⟩ := (eq _).mp cX
  refine ⟨c,ci,fun u uc => ?_,ne⟩
  by_contra h
  exact p u uc ((eq _).mpr ⟨oi _ ci _ uc,h⟩)

end IU13B1.Large
