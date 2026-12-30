import SharpActualEMSilverWindow
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 27000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {A b r L Y Z i F a j U : V.obj} {P J : V.obj → Prop}

/-- Use the two final entries of M as alternatives at k. Both tuples
read their earlier entries from M and their later entries from Z. -/
theorem SharpEMJointWindow.tuples {n k : V.obj}
    (win : SharpEMJointWindow V A P J b n r L Y Z i F a)
    (nw : V.mem n V.omega) (kn : V.mem k n) (oi : V.Ordinal i) (oj : V.Ordinal j)
    (ij : V.mem i j) (ju : V.sub j U) (M : V.obj) (mm : V.Map M (V.succ (V.succ n)) Y)
    (inc : ∀ l m, V.mem l (V.succ (V.succ n)) → V.mem m (V.succ (V.succ n)) →
      V.mem l m → V.mem (V.app M l) (V.app M m)) :
    ∃ u s t, P u ∧ J u ∧ V.mem u j ∧
      sharpEMFrameLater V U (fun z => P z ∧ V.mem z j) u n s ∧
      sharpEMFrameLater V U (fun z => P z ∧ V.mem z j) u n t ∧
      V.mem (V.app s k) Y ∧ V.mem (V.app t k) Y ∧ V.mem (V.app t k) (V.app s k) ∧
      (∀ h, V.mem h n → h ≠ k → V.app s h = V.app t h) ∧
      ∀ h, V.mem h n → V.mem k h → V.app s h = V.app Z h := by
  let D := V.succ (V.succ n)
  have no := ord_mem V.omega_ord nw
  have od : V.Ordinal D := sharp_em_succ_ordinal (sharp_em_succ_ordinal no)
  have ns : V.mem n (V.succ n) := (V.mem_succ _ _).mpr (.inr rfl)
  have sd : V.mem (V.succ n) D := (V.mem_succ _ _).mpr (.inr rfl)
  have nd := od.1 _ sd _ ns
  have lift : V.sub n D := od.1 _ nd
  have zero : V.mem V.empty D := by
    rcases V.omega_ord.2.2 _ _ V.laws.infinity.1.1 nw with e|en|ne
    · exact e.symm ▸ nd
    · exact lift _ en
    · exact (V.laws.empty_spec _ ne).elim
  let u := V.app M V.empty
  have uy : V.mem u Y := (mm.2 _ zero).1
  have ou := ord_mem oi (win.moving _ uy).2.2.2
  have yj (w) (wy : V.mem w Y) := oj.1 _ ij _ (win.moving _ wy).2.2.2
  have zj (h) (hn : V.mem h n) := oj.1 _ ij _ (win.fixedMap.2 _ hn).1
  have later {w} (uw : V.mem u w) : ¬ V.mem w u :=
    fun wu => IU16410.not_self V _ (ou.1 _ wu _ uw)
  have good (q) (qd : V.mem q D) :
      (P (V.app M q) ∧ V.mem (V.app M q) j) ∧ ¬ V.mem (V.app M q) u := by
    have mq := (mm.2 _ qd).1
    refine ⟨⟨(win.moving _ mq).2.1,yj _ mq⟩,?_⟩
    rcases od.2.2 _ _ zero qd with e|eq|qe
    · subst q
      exact IU16410.not_self V _
    · exact later (inc _ _ zero qd eq)
    · exact (V.laws.empty_spec _ qe).elim
  have anti {q w} (wn : V.mem w n) (qw : V.mem q w) : ¬ V.mem w q :=
    fun wq => IU16410.not_self V _ ((ord_mem no wn).1 _ qw _ wq)
  have build (l) (ld : V.mem l D) (high : V.sub n l) :
      ∃ s, sharpEMFrameLater V U (fun z => P z ∧ V.mem z j) u n s ∧
        V.app s k = V.app M l ∧
        (∀ h, V.mem h n → V.mem h k → V.app s h = V.app M h) ∧
        ∀ h, V.mem h n → V.mem k h → V.app s h = V.app Z h := by
    obtain ⟨R,rel⟩ := V.relate n U (push k (push M (push Z (V.env (V.app M l)))))
      (fun v => (v 0 = v 2 → v 1 = v 5) ∧
        (V.mem (v 0) (v 2) → V.atPair (v 3) (v 0) (v 1)) ∧
        (V.mem (v 2) (v 0) → V.atPair (v 4) (v 0) (v 1))) (by int16410)
    change V.Rel n U R (fun h x => (h = k → x = V.app M l) ∧
      (V.mem h k → V.atPair M h x) ∧ (V.mem k h → V.atPair Z h x)) at rel
    obtain ⟨s,sm,read⟩ := select rel (fun h hn => by
      rcases no.2.2 _ _ hn kn with e|hk|kh
      · subst h
        exact ⟨_,ju _ (yj _ (mm.2 _ ld).1),fun _ => rfl,
          fun e => (IU16410.not_self V _ e).elim,fun e => (IU16410.not_self V _ e).elim⟩
      · have val := mm.2 _ (lift _ hn)
        exact ⟨_,ju _ (yj _ val.1),fun e => (IU16410.not_self V k (e ▸ hk)).elim,
          fun _ => val.2,fun e => (anti kn hk e).elim⟩
      · exact ⟨_,ju _ (zj _ hn),fun e => (IU16410.not_self V k (e ▸ kh)).elim,
          fun e => (anti hn kh e).elim,fun _ => (win.fixedMap.2 _ hn).2⟩)
    have mid := (read k kn).1 rfl
    have left (h) (hn : V.mem h n) (hk : V.mem h k) :=
      (map_at mm ((read h hn).2.1 hk)).symm
    have right (h) (hn : V.mem h n) (kh : V.mem k h) :=
      (map_at win.fixedMap ((read h hn).2.2 kh)).symm
    refine ⟨s,⟨sm,?_,?_⟩,mid,left,right⟩
    · intro h hn
      rcases no.2.2 _ _ hn kn with e|hk|kh
      · rw [e,mid]
        exact good _ ld
      · rw [left _ hn hk]
        exact good _ (lift _ hn)
      · rw [right _ hn kh]
        exact ⟨⟨(win.fixed _ hn).2.1,zj _ hn⟩,later ((win.fixed _ hn).2.2 _ uy)⟩
    · intro q h qn hn qh
      rcases no.2.2 _ _ hn kn with e|hk|kh
      · subst h
        rw [left _ qn qh,mid]
        exact inc _ _ (lift _ qn) ld (high _ qn)
      · rw [left _ qn ((ord_mem no kn).1 _ hk _ qh),left _ hn hk]
        exact inc _ _ (lift _ qn) (lift _ hn) qh
      · rw [right _ hn kh]
        rcases no.2.2 _ _ qn kn with e|qk|kq
        · rw [e,mid]
          exact (win.fixed _ hn).2.2 _ (mm.2 _ ld).1
        · rw [left _ qn qk]
          exact (win.fixed _ hn).2.2 _ (mm.2 _ (lift _ qn)).1
        · rw [right _ qn kq]
          exact win.increasing _ _ qn hn qh
  obtain ⟨s,ls,sk,sl,sr⟩ := build _ sd (fun _ hn => (V.mem_succ _ _).mpr (.inl hn))
  obtain ⟨t,lt,tk,tl,tr⟩ := build _ nd (fun _ hn => hn)
  refine ⟨u,s,t,(win.moving _ uy).2.1,(win.moving _ uy).1,yj _ uy,ls,lt,?_,?_,?_,?_,sr⟩
  · rw [sk]
    exact (mm.2 _ sd).1
  · rw [tk]
    exact (mm.2 _ nd).1
  · rw [sk,tk]
    exact inc _ _ nd sd ns
  · intro h hn ne
    rcases no.2.2 _ _ hn kn with e|hk|kh
    · exact (ne e).elim
    · exact (sl _ hn hk).trans (tl _ hn hk).symm
    · exact (sr _ hn kh).trans (tr _ hn kh).symm

end IU13B2.Dyadic.InternalTree.Loom
