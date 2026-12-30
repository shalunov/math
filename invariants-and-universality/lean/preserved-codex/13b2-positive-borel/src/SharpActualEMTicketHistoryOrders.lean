import SharpActualEMTicketHistories
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A a F H : V.obj}

/-- Every point belongs to an earlier or equal successor level with a
genuine internal wellorder. Select its first appearance inside V. -/
theorem sharp_actual_em_ticket_history_point
    (oa : V.Ordinal a) (run : SharpEMTicketHistory V A a F H) :
    ∀ n, V.mem n (V.succ a) → ∀ x, V.mem x (V.app F n) →
      ∃ i, V.mem i (V.succ n) ∧ V.mem x (V.app F i) ∧
        SharpActualSetWellorder V (V.app F i) (V.app H i) := by
  have sa := sharp_em_succ_ordinal oa
  obtain ⟨_,_,rfl,mf,rule⟩ := run.levels
  intro n na x xn
  obtain ⟨D,read⟩ := V.cut (V.succ n) (push F (V.env x))
    (fun s => ∃ W, V.atPair (s 1) (s 0) W ∧ V.mem (s 2) W) (by int16410)
  change ∀ i, V.mem i D ↔ V.mem i (V.succ n) ∧ ∃ W, V.atPair F i W ∧ V.mem x W at read
  have nd := (read n).mpr ⟨(V.mem_succ _ _).mpr (.inr rfl),_,(mf.2 _ na).2,xn⟩
  obtain ⟨i,idi,first⟩ := V.laws.foundation D (nonempty_set nd)
  obtain ⟨hin,W,w,xw⟩ := (read i).mp idi
  have ia := ((V.mem_succ _ _).mp hin).elim (sa.1 _ na i) (fun e => e.symm ▸ na)
  rw [← map_at mf w] at xw
  refine ⟨i,hin,xw,?_⟩
  have ri := rule i _ (mf.2 _ ia).2
  by_cases succ : ∃ j, V.mem j i ∧ i = V.succ j
  · obtain ⟨j,ji,e⟩ := succ
    by_cases empty : V.app F j = V.empty
    · have hs := ri.1 j _ ji e (mf.2 _ (sa.1 _ ia _ ji)).2
      have singleton : V.app F i = V.singleton V.empty :=
        hs.elim And.right (fun h => (h.1 empty).elim)
      have eq (u : V.obj) (hu : V.mem u (V.app F i)) : u = V.empty := by
        rw [singleton] at hu
        exact ((V.laws.pair_spec _ _ _).mp hu).elim id id
      have no := run.first _ ia _ ji e empty
      refine ⟨fun u _ => no u u, fun u v _ _ _ _ uv => (no u v uv).elim,
        fun u v hu hv => .inl ((eq _ hu).trans (eq _ hv).symm),?_⟩
      rintro X sub ⟨u,h⟩
      exact ⟨u,h,fun v k => .inl ((eq _ (sub _ h)).trans (eq _ (sub _ k)).symm)⟩
    obtain ⟨_,_,_,_,_,_,step⟩ := run.next _ ia _ ji e empty
    exact step.order
  · obtain ⟨j,Y,ji,jy,xy⟩ := (ri.2 succ _).mp xw
    have jn := (sharp_em_succ_ordinal (ord_mem sa na)).1 _ hin _ ji
    exact (first j ji ((read j).mpr ⟨jn,Y,jy,xy⟩)).elim

/-- The limit union really wellorders its level. For a nonempty internal
subset, choose one member, take a successor supporting it, and minimize
inside that initial segment. -/
theorem sharp_actual_em_ticket_history_wellorder
    (oa : V.Ordinal a) (run : SharpEMTicketHistory V A a F H) :
    ∀ n, V.mem n (V.succ a) → SharpActualSetWellorder V (V.app F n) (V.app H n) := by
  intro n na
  have sa := sharp_em_succ_ordinal oa
  have sn := sharp_em_succ_ordinal (ord_mem sa na)
  have point := sharp_actual_em_ticket_history_point oa run n na
  have prior := sharp_actual_em_ticket_history_initial oa run
  have init := prior n na
  have lift (i : V.obj) (hin : V.mem i (V.succ n)) : V.mem i (V.succ a) :=
    ((V.mem_succ _ _).mp hin).elim (sa.1 _ na i) (fun e => e.symm ▸ na)
  have two (x y : V.obj) (xn : V.mem x (V.app F n)) (yn : V.mem y (V.app F n)) :
      ∃ i, V.mem i (V.succ n) ∧ V.mem x (V.app F i) ∧ V.mem y (V.app F i) ∧
        SharpActualSetWellorder V (V.app F i) (V.app H i) := by
    obtain ⟨i,hin,xi,oi⟩ := point _ xn
    obtain ⟨j,hjn,yj,oj⟩ := point _ yn
    rcases sn.2.2 _ _ hin hjn with eq|ij|ji
    · subst j
      exact ⟨i,hin,xi,yj,oi⟩
    · exact ⟨j,hjn,(prior j (lift _ hjn) i ((V.mem_succ _ _).mpr (.inl ij))).1 _ xi,yj,oj⟩
    · exact ⟨i,hin,xi,(prior i (lift _ hin) j ((V.mem_succ _ _).mpr (.inl ji))).1 _ yj,oi⟩
  have edge (i : V.obj) (hin : V.mem i (V.succ n)) (x y : V.obj)
      (xi : V.mem x (V.app F i)) (yi : V.mem y (V.app F i)) :
      V.atPair (V.app H n) x y ↔ V.atPair (V.app H i) x y := by
    rw [(init _ hin).2 _ _ xi ((init _ hin).1 _ yi)]
    simp [yi]
  constructor
  · intro x xn
    obtain ⟨i,hin,xi,oi⟩ := point _ xn
    exact fun e => oi.irrefl _ xi ((edge _ hin _ _ xi xi).mp e)
  · intro x y z xn yn zn xy yz
    obtain ⟨i,hin,xi,yi,oi⟩ := two _ _ xn yn
    by_cases zi : V.mem z (V.app F i)
    · exact (edge _ hin _ _ xi zi).mpr (oi.trans _ _ _ xi yi zi
        ((edge _ hin _ _ xi yi).mp xy) ((edge _ hin _ _ yi zi).mp yz))
    · exact ((init _ hin).2 _ _ xi zn).mpr (.inl zi)
  · intro x y xn yn
    obtain ⟨i,hin,xi,yi,oi⟩ := two _ _ xn yn
    rw [edge _ hin _ _ xi yi,edge _ hin _ _ yi xi]
    exact oi.linear _ _ xi yi
  · rintro X sub ⟨x,xx⟩
    obtain ⟨i,hin,xi,oi⟩ := point _ (sub _ xx)
    obtain ⟨Y,read⟩ := V.cut X (V.env (V.app F i))
      (fun s => V.mem (s 0) (s 1)) (by int16410)
    change ∀ u, V.mem u Y ↔ V.mem u X ∧ V.mem u (V.app F i) at read
    obtain ⟨u,uy,first⟩ := oi.least Y (fun _ h => ((read _).mp h).2)
      ⟨x,(read x).mpr ⟨xx,xi⟩⟩
    obtain ⟨ux,ui⟩ := (read u).mp uy
    refine ⟨u,ux,fun v vx => ?_⟩
    by_cases vi : V.mem v (V.app F i)
    · rw [edge _ hin _ _ ui vi]
      exact first v ((read v).mpr ⟨vx,vi⟩)
    · exact .inr (((init _ hin).2 _ _ ui (sub _ vx)).mpr (.inl vi))

theorem sharp_actual_em_ticket_cap_minima
    (oa : V.Ordinal a) (run : SharpEMTicketHistory V A a F H) :
    sharpEMMinima V (V.app F a) (V.app H a) :=
  sharp_actual_em_wellorder_minima
    (sharp_actual_em_ticket_history_wellorder oa run a ((V.mem_succ _ _).mpr (.inr rfl)))

end IU13B2.Dyadic.InternalTree.Loom
