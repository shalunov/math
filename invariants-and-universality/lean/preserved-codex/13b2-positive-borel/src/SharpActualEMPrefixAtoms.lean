import SharpActualEMTuplePlain
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {d : V.obj}

private theorem emPrefixDefault {a W : V.obj} (am : V.Map a V.omega W) (m : V.obj) :
    ∃ u, V.Map u V.omega W ∧ ∀ h, V.mem h V.omega →
      (V.mem h m → V.app u h = V.app a h) ∧
      (¬ V.mem h m → V.app u h = V.app a V.empty) := by
  obtain ⟨u,r⟩ := V.relate V.omega W (push m (push a (V.env (V.app a V.empty))))
    (fun s => (V.mem (s 0) (s 2) → V.atPair (s 3) (s 0) (s 1)) ∧
      (¬ V.mem (s 0) (s 2) → s 1 = s 4)) (by int16410)
  change V.Rel V.omega W u (fun h y => (V.mem h m → V.atPair a h y) ∧
    (¬ V.mem h m → y = V.app a V.empty)) at r
  obtain ⟨um,read⟩ := r.map (fun h hw => by
    by_cases hm : V.mem h m
    · exact ⟨_,(am.2 _ hw).1,⟨fun _ => (am.2 _ hw).2,fun no => (no hm).elim⟩,
        fun _ _ p => (map_at am (p.1 hm)).symm⟩
    · exact ⟨_,(am.2 _ V.laws.infinity.1.1).1,⟨fun yes => (hm yes).elim,fun _ => rfl⟩,
        fun _ _ p => p.2 hm⟩)
  exact ⟨u,um,fun h hw => ⟨fun hm => (map_at am ((read _ hw).1 hm)).symm,(read _ hw).2⟩⟩

/-- One nonempty internal prefix suffices for the old atomic diagram
and for the comparisons with both trial values. -/
theorem sharp_actual_em_prefix_diagram (G : SharpEMDecoder V) (dc : V.mem d G.C) :
    ∃ m, V.mem m V.omega ∧ V.mem V.empty m ∧ ∀ A W C E S a b x y,
      sharpEMTicketFrame V A W C E S → sharpEMNoQuantifier V G.C G.Fl G.Fr G.Bdy d →
      V.Map a V.omega W → V.Map b V.omega W →
      (∀ h l, V.mem h m → V.mem l m →
        (V.app a h = V.app a l ↔ V.app b h = V.app b l) ∧
        (V.mem (V.app a h) (V.app a l) ↔ V.mem (V.app b h) (V.app b l)) ∧
        (V.mem (V.app a h) A ↔ V.mem (V.app b h) A)) →
      V.mem x W → V.mem y W → (V.mem x A ↔ V.mem y A) →
      (∀ h, V.mem h m →
        (x = V.app a h ↔ y = V.app b h) ∧
        (V.mem x (V.app a h) ↔ V.mem y (V.app b h)) ∧
        (V.mem (V.app a h) x ↔ V.mem (V.app b h) y)) →
      (sharpEMInst V W S d a x ↔ sharpEMInst V W S d b y) := by
  obtain ⟨n,nw,read⟩ := sharp_actual_em_instance_prefix G dc
  let m := V.succ n
  have mw := V.laws.infinity.1.2 n nw
  have zm : V.mem V.empty m := by
    rcases V.omega_ord.2.2 _ _ V.laws.infinity.1.1 nw with eq|en|ne
    · exact (V.mem_succ _ _).mpr (.inr eq)
    · exact (V.mem_succ _ _).mpr (.inl en)
    · exact (V.laws.empty_spec _ ne).elim
  refine ⟨m,mw,zm,?_⟩
  intro A W C E S a b x y f qf am bm atoms xw yw mark trial
  obtain ⟨u,um,ua⟩ := emPrefixDefault am m
  obtain ⟨v,vm,vb⟩ := emPrefixDefault bm m
  have lift : V.sub n m := fun _ hn => (V.mem_succ _ _).mpr (.inl hn)
  have left := read _ _ _ _ _ _ _ f am um (fun _ hn =>
    ((ua _ (V.omega_ord.1 _ nw _ hn)).1 (lift _ hn)).symm) x xw
  have right := read _ _ _ _ _ _ _ f bm vm (fun _ hn =>
    ((vb _ (V.omega_ord.1 _ nw _ hn)).1 (lift _ hn)).symm) y yw
  have slot (h) (hw : V.mem h V.omega) :
      ∃ k, V.mem k m ∧ V.app u h = V.app a k ∧ V.app v h = V.app b k := by
    by_cases hm : V.mem h m
    · exact ⟨h,hm,(ua _ hw).1 hm,(vb _ hw).1 hm⟩
    · exact ⟨_,zm,(ua _ hw).2 hm,(vb _ hw).2 hm⟩
  refine left.trans ((sharp_actual_em_atom_instance G f qf um vm ?_ xw yw mark ?_).trans right.symm)
  · intro h l hw lw
    obtain ⟨k,km,hk,hk'⟩ := slot h hw
    obtain ⟨r,rm,lr,lr'⟩ := slot l lw
    rw [hk,hk',lr,lr']
    exact atoms k r km rm
  · intro h hw
    obtain ⟨k,km,hk,hk'⟩ := slot h hw
    rw [hk,hk']
    exact trial k km

theorem sharp_actual_em_prefix_atoms (G : SharpEMDecoder V) (dc : V.mem d G.C) :
    ∃ m, V.mem m V.omega ∧ V.mem V.empty m ∧ ∀ A W C E S a b x y,
      sharpEMTicketFrame V A W C E S → sharpEMNoQuantifier V G.C G.Fl G.Fr G.Bdy d →
      V.Map a V.omega W → V.Map b V.omega W →
      (∀ h l, V.mem h V.omega → V.mem l V.omega →
        (V.app a h = V.app a l ↔ V.app b h = V.app b l) ∧
        (V.mem (V.app a h) (V.app a l) ↔ V.mem (V.app b h) (V.app b l)) ∧
        (V.mem (V.app a h) A ↔ V.mem (V.app b h) A)) →
      V.mem x W → V.mem y W → (V.mem x A ↔ V.mem y A) →
      (∀ h, V.mem h m →
        (x = V.app a h ↔ y = V.app b h) ∧
        (V.mem x (V.app a h) ↔ V.mem y (V.app b h)) ∧
        (V.mem (V.app a h) x ↔ V.mem (V.app b h) y)) →
      (sharpEMInst V W S d a x ↔ sharpEMInst V W S d b y) := by
  obtain ⟨m,mw,zm,read⟩ := sharp_actual_em_prefix_diagram G dc
  refine ⟨m,mw,zm,?_⟩
  intro A W C E S a b x y f qf am bm atoms
  exact read _ _ _ _ _ _ _ _ _ f qf am bm (fun h l hm lm =>
    atoms h l (V.omega_ord.1 _ mw h hm) (V.omega_ord.1 _ mw l lm))

end IU13B2.Dyadic.InternalTree.Loom
