import SharpActualEMTupleAtoms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ W i n s t a b x y C E S d : V.obj} {P : V.obj → Prop}

private theorem atomForward {L R M N B p : V.obj}
    (am : V.Map a V.omega W) (bm : V.Map b V.omega W)
    (atoms : ∀ h l, V.mem h V.omega → V.mem l V.omega →
      (V.app a h = V.app a l ↔ V.app b h = V.app b l) ∧
      (V.mem (V.app a h) (V.app a l) ↔ V.mem (V.app b h) (V.app b l)) ∧
      (V.mem (V.app a h) A ↔ V.mem (V.app b h) A))
    (sat : sharpAtomic V L R M N B A p a) : sharpAtomic V L R M N B A p b := by
  rcases sat with ⟨h,l,z,ph,pl,hz,lz⟩|⟨h,l,z,v,ph,pl,hz,lv,zv⟩|⟨h,z,ph,hz,za⟩
  · have hw := (pair_domain am hz).1
    have lw := (pair_domain am lz).1
    have eq := (atoms _ _ hw lw).1.mp ((map_at am hz).trans (map_at am lz).symm)
    exact .inl ⟨h,l,_,ph,pl,(bm.2 _ hw).2,eq.symm ▸ (bm.2 _ lw).2⟩
  · have hw := (pair_domain am hz).1
    have lw := (pair_domain am lv).1
    refine .inr (.inl ⟨h,l,_,_,ph,pl,(bm.2 _ hw).2,(bm.2 _ lw).2,(atoms _ _ hw lw).2.1.mp ?_⟩)
    rw [map_at am hz,map_at am lv]
    exact zv
  · have hw := (pair_domain am hz).1
    exact .inr (.inr ⟨h,_,ph,(bm.2 _ hw).2,(atoms _ _ hw hw).2.2.mp ((map_at am hz).symm ▸ za)⟩)

/-- The atomic diagram determines every internally quantifier-free truth
value, without restricting the number of slots used. -/
theorem sharp_actual_em_atom_plain (G : SharpEMDecoder V)
    (f : sharpEMTicketFrame V A W C E S) (qf : sharpEMNoQuantifier V G.C G.Fl G.Fr G.Bdy d)
    (am : V.Map a V.omega W) (bm : V.Map b V.omega W)
    (atoms : ∀ h l, V.mem h V.omega → V.mem l V.omega →
      (V.app a h = V.app a l ↔ V.app b h = V.app b l) ∧
      (V.mem (V.app a h) (V.app a l) ↔ V.mem (V.app b h) (V.app b l)) ∧
      (V.mem (V.app a h) A ↔ V.mem (V.app b h) A)) : V.atPair S d a ↔ V.atPair S d b := by
  apply sharp_actual_em_profile_truth G f qf am bm
  intro p _
  refine ⟨atomForward am bm atoms,atomForward bm am ?_⟩
  intro h l hw lw
  obtain ⟨eq,mem,mark⟩ := atoms _ _ hw lw
  exact ⟨eq.symm,mem.symm,mark.symm⟩

theorem sharp_actual_em_tuple_plain (G : SharpEMDecoder V)
    (f : sharpEMTicketFrame V A W C E S) (qf : sharpEMNoQuantifier V G.C G.Fl G.Fr G.Bdy d)
    (og : V.Ordinal γ) (ag : V.sub A γ)
    (ord : ∀ x, P x → V.Ordinal x ∧ V.mem γ x) (pi : P i) (on : V.Ordinal n)
    (ls : sharpEMFrameLater V W P i n s) (lt : sharpEMFrameLater V W P i n t)
    (am : V.Map a V.omega W) (bm : V.Map b V.omega W)
    (mv : ∀ h, V.mem h V.omega → sharpEMFrameVaries V A i n s t (V.app a h) (V.app b h)) :
    V.atPair S d a ↔ V.atPair S d b :=
  sharp_actual_em_atom_plain G f qf am bm (sharp_actual_em_tuple_atoms og ag ord pi on ls lt mv)

/-- For a pushed trial the only additional comparisons are with the new
value and its mark bit. The split into zero and successor is internal. -/
theorem sharp_actual_em_atom_instance (G : SharpEMDecoder V)
    (f : sharpEMTicketFrame V A W C E S) (qf : sharpEMNoQuantifier V G.C G.Fl G.Fr G.Bdy d)
    (am : V.Map a V.omega W) (bm : V.Map b V.omega W)
    (atoms : ∀ h l, V.mem h V.omega → V.mem l V.omega →
      (V.app a h = V.app a l ↔ V.app b h = V.app b l) ∧
      (V.mem (V.app a h) (V.app a l) ↔ V.mem (V.app b h) (V.app b l)) ∧
      (V.mem (V.app a h) A ↔ V.mem (V.app b h) A))
    (xw : V.mem x W) (yw : V.mem y W) (mark : V.mem x A ↔ V.mem y A)
    (trial : ∀ h, V.mem h V.omega →
      (x = V.app a h ↔ y = V.app b h) ∧
      (V.mem x (V.app a h) ↔ V.mem y (V.app b h)) ∧
      (V.mem (V.app a h) x ↔ V.mem (V.app b h) y)) :
    sharpEMInst V W S d a x ↔ sharpEMInst V W S d b y := by
  obtain ⟨u,um,au⟩ := sharp_assignment_push_exists xw am
  obtain ⟨v,vm,bv⟩ := sharp_assignment_push_exists yw bm
  have us (h) (hw : V.mem h V.omega) :=
    map_at um (au.2 h (V.succ h) _ hw rfl (am.2 _ hw).2)
  have vs (h) (hw : V.mem h V.omega) :=
    map_at vm (bv.2 h (V.succ h) _ hw rfl (bm.2 _ hw).2)
  have eq : V.atPair S d u ↔ V.atPair S d v := by
    apply sharp_actual_em_atom_plain G f qf um vm
    intro h l hw lw
    rcases V.pred h hw with rfl|⟨k,kw,rfl⟩ <;> rcases V.pred l lw with rfl|⟨m,mw,rfl⟩
    · rw [map_at um au.1,map_at vm bv.1]
      exact ⟨iff_of_true rfl rfl,iff_of_false (IU16410.not_self V _) (IU16410.not_self V _),mark⟩
    · rw [map_at um au.1,map_at vm bv.1,us m mw,vs m mw]
      exact ⟨(trial _ mw).1,(trial _ mw).2.1,mark⟩
    · rw [map_at um au.1,map_at vm bv.1,us k kw,vs k kw]
      exact ⟨eq_comm.trans ((trial _ kw).1.trans eq_comm),(trial _ kw).2.2,(atoms _ _ kw kw).2.2⟩
    · rw [us k kw,vs k kw,us m mw,vs m mw]
      exact atoms _ _ kw mw
  constructor
  · rintro ⟨z,zm,az,sat⟩
    exact ⟨v,vm,bv,eq.mp (sharp_assignment_push_unique am zm um az au ▸ sat)⟩
  · rintro ⟨z,zm,bz,sat⟩
    exact ⟨u,um,au,eq.mpr (sharp_assignment_push_unique bm zm vm bz bv ▸ sat)⟩

end IU13B2.Dyadic.InternalTree.Loom
