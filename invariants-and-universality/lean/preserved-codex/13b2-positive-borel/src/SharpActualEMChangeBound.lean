import SharpActualEMSliceSelectors
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U γ x i n k s t A a d : V.obj} {J : V.obj → Prop}

private def emChangeBelow (V : ZFCModel.{0}) (x γ a n : V.obj) : Prop :=
  ∃ b, V.mem b x ∧ V.sub γ b ∧
    ∀ h y, V.mem h n → V.atPair a h y → V.mem y x → V.mem y b

/-- One strict bound below a limit ordinal suffices for the values of
the whole internal prefix which belong to that ordinal. -/
theorem sharp_actual_em_change_bound (ox : V.Ordinal x)
    (lim : ¬ ∃ z, V.mem z x ∧ x = V.succ z) (gx : V.mem γ x)
    (am : V.Map a V.omega U) (nw : V.mem n V.omega) :
    ∃ b, V.mem b x ∧ V.sub γ b ∧
      ∀ h, V.mem h n → V.mem (V.app a h) x → V.mem (V.app a h) b := by
  have step (m : V.obj) (_ : V.mem m V.omega) (old : emChangeBelow V x γ a m) :
      emChangeBelow V x γ a (V.succ m) := by
    obtain ⟨b,bx,gb,prev⟩ := old
    have next : ∃ c, V.mem c x ∧ V.sub b c ∧ (V.mem (V.app a m) x → V.mem (V.app a m) c) := by
      by_cases hx : V.mem (V.app a m) x
      · have sx := (sharp_em_succ_le (ord_mem ox hx) ox hx).resolve_left
          (fun e => lim ⟨_,hx,e.symm⟩)
        have hs := (V.mem_succ (V.app a m) (V.app a m)).mpr (.inr rfl)
        rcases ox.2.2 _ _ bx sx with eq|bs|sb
        · exact ⟨b,bx,fun _ h => h,fun _ => eq.symm ▸ hs⟩
        · exact ⟨_,sx,(ord_mem ox sx).1 _ bs,fun _ => hs⟩
        · exact ⟨b,bx,fun _ h => h,fun _ => (ord_mem ox bx).1 _ sb _ hs⟩
      · exact ⟨b,bx,fun _ h => h,fun h => (hx h).elim⟩
    obtain ⟨c,cx,bc,cur⟩ := next
    refine ⟨c,cx,fun _ h => bc _ (gb _ h),fun h y hn hy yx => ?_⟩
    rcases (V.mem_succ _ _).mp hn with hm|rfl
    · exact bc _ (prev _ _ hm hy yx)
    · rw [← map_at am hy] at yx ⊢
      exact cur yx
  have bound : emChangeBelow V x γ a n :=
    V.induct (push x (push γ (V.env a)))
      (fun r => emChangeBelow V (r 1) (r 2) (r 3) (r 0))
      (by unfold emChangeBelow Sets.sub; int16410)
      ⟨γ,gx,fun _ h => h,fun _ _ h => (V.laws.empty_spec _ h).elim⟩ step n nw
  obtain ⟨b,bx,gb,vals⟩ := bound
  exact ⟨b,bx,gb,fun h hn => vals _ _ hn (am.2 _ (V.omega_ord.1 _ nw _ hn)).2⟩

/-- After only the last coordinate moves, the common entries of the
other coordinates lie below its new value. -/
theorem sharp_actual_em_change_last (ord : ∀ r, J r → V.Ordinal r) (ji : J i)
    (_nw : V.mem n V.omega) (kn : V.mem k n)
    (last : ∀ h, V.mem h n → h ≠ k → V.mem h k)
    (_ls : sharpEMFrameLater V U J i n s) (lt : sharpEMFrameLater V U J i n t)
    (rest : ∀ h, V.mem h n → h ≠ k → V.app s h = V.app t h)
    (varies : ∀ h, V.mem h V.omega → sharpEMFrameVaries V A i n s t (V.app a h) (V.app d h)) :
    ∀ h, V.mem h V.omega →
      (V.app a h = V.app d h ∧ (V.app a h = A ∨ V.mem (V.app a h) (V.app t k))) ∨
      (V.app a h = V.app s k ∧ V.app d h = V.app t k) := by
  obtain ⟨jt,notBelow⟩ := lt.2.1 _ kn
  have ot := ord _ jt
  have sub : V.sub i (V.app t k) := by
    rcases sharp_actual_em_receiver_compare (ord _ ji) ot with eq|it|ti
    · rw [eq]
      exact fun _ h => h
    · exact ot.1 _ it
    · exact (notBelow ti).elim
  intro h hw
  rcases varies _ hw with ⟨eq,fixed⟩|⟨j,jn,ja,jd⟩
  · exact .inl ⟨eq,fixed.imp id (sub _)⟩
  by_cases e : j = k
  · subst j
    exact .inr ⟨ja.symm,jd.symm⟩
  · have eq := (ja.symm.trans (rest _ jn e)).trans jd
    have less := lt.2.2 _ _ jn kn (last _ jn e)
    exact .inl ⟨eq,.inr (eq.symm ▸ jd ▸ less)⟩

end IU13B2.Dyadic.InternalTree.Loom
