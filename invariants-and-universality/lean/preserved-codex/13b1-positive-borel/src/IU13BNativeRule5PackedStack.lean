import IU13BNativeRule5Compress
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

/-- Tagging the members of a value compresses an assignment by another level. -/
def ReadValue (V : ZFCModel.{0}) (Low Small Zero One e i x : V.obj) :=
  ∀ z, V.mem z Low → (V.mem z x ↔ ScopedTaggedRead V Small Zero One e i z)

theorem value_code (l s z o e i x : Nat) :
    codesIn (fun V _ r => ReadValue V (r l) (r s) (r z) (r o) (r e) (r i) (r x)) :=
  changeCode (ciBall l (ciIff (ciMem 0 (x+1))
    (tagged_read_formula (s+1) (z+1) (o+1) (e+1) (i+1) 0))) (fun _ _ _ => Iff.rfl)

def Packs (V : ZFCModel.{0}) (Low Small e a : V.obj) :=
  V.Map a V.omega Low ∧
  ∀ i, V.mem i V.omega → ReadValue V Low Small V.empty V.one e i (V.app a i)

theorem tag_in_rank {β W Small i x : V.obj}
    (o : V.Ordinal β) (w : levels V β W) (tg : Tags V Small)
    (sm : V.mem Small (V.app W β)) (im : V.mem i Small) (xm : V.mem x (V.app W β)) :
    ∃ p, V.mem p (V.app W β) ∧ NativeTaggedSlot V Small V.empty V.one i x p := by
  obtain ⟨b,bb,s⟩ := (w.2 _ (at_top _ _) _).mp sm
  obtain ⟨c,cb,t⟩ := (w.2 _ (at_top _ _) _).mp xm
  have common : ∃ r, V.mem r β ∧ V.sub Small (V.app W r) ∧ V.sub x (V.app W r) := by
    rcases o.2.2 _ _ bb cb with eq|lt|lt
    · exact ⟨b,bb,s,eq.symm ▸ t⟩
    · exact ⟨c,cb,fun _ u => w.mono o (below_top cb) lt _ (s _ u),t⟩
    · exact ⟨b,bb,s,fun _ u => w.mono o (below_top bb) lt _ (t _ u)⟩
  obtain ⟨r,rb,inc,last⟩ := common
  obtain ⟨p,pr,h⟩ := tag_build tg inc im last
  exact ⟨p,(w.2 _ (at_top _ _) _).mpr ⟨r,rb,(V.laws.power_spec _ _).mp pr⟩,h⟩

theorem pack_bounded_stack {β W Small a b : V.obj}
    (o : V.Ordinal β) (w : levels V β W) (tg : Tags V Small)
    (bb : V.mem b β) (sm : V.mem Small (V.app W b))
    (am : V.Map a V.omega (V.app W β))
    (bounded : ∀ i, V.mem i V.omega → V.sub (V.app a i) (V.app W b)) :
    ∃ e, V.mem e (V.app W β) ∧ Packs V (V.app W β) Small e a := by
  obtain ⟨e,read⟩ := V.cut (V.app W b)
    (push V.omega (push a (push Small (push V.empty (V.env V.one)))))
    (fun r => ∃ i x z, V.mem i (r 1) ∧ V.atPair (r 2) i x ∧ V.mem z x ∧
      NativeTaggedSlot V (r 3) (r 4) (r 5) i z (r 0))
    (by unfold NativeTaggedSlot; sets16410)
  change ∀ p, V.mem p e ↔ V.mem p (V.app W b) ∧
    ∃ i x z, V.mem i V.omega ∧ V.atPair a i x ∧ V.mem z x ∧
      NativeTaggedSlot V Small V.empty V.one i z p at read
  refine ⟨e,(w.2 _ (at_top _ _) _).mpr ⟨b,bb,fun _ h => ((read _).mp h).1⟩,am,?_⟩
  obtain ⟨Wb,wb⟩ := w.restrict o bb
  have eq := w.agree wb o (below_top bb) (at_top _ _)
  intro i iw z _
  constructor
  · intro zx
    obtain ⟨p,pr,tag⟩ := tag_in_rank (ord_mem o bb) wb tg (eq ▸ sm) (tg.nat _ iw)
      (eq ▸ bounded _ iw _ zx)
    exact ⟨p,(read _).mpr ⟨eq.symm ▸ pr,i,_,z,iw,(am.2 _ iw).2,zx,tag⟩,
      native_bounded_tagged_slot_iff.mpr tag⟩
  · rintro ⟨p,pe,tag⟩
    obtain ⟨_,j,x,y,_,ax,yx,t⟩ := (read _).mp pe
    obtain ⟨rfl,rfl⟩ := tag_injective tg.nat tg.pairs (tg.nat _ iw)
      (native_bounded_tagged_slot_iff.mp tag) t
    exact (map_at am ax).symm ▸ yx

theorem pack_actual_prefix {β W Small a q g : V.obj}
    (o : V.Ordinal β) (w : levels V β W) (tg : Tags V Small)
    (sp : V.mem (V.power Small) (V.app W β)) (qw : V.mem q V.omega)
    (cut : NativePaddedDcpPrefix V (V.app W β) V.omega V.empty q g a) :
    ∃ e, V.mem e (V.app W β) ∧ Packs V (V.app W β) Small e a := by
  obtain ⟨b,bb,sm,xs⟩ := finite_envelope o w sp qw cut.1
  apply pack_bounded_stack o w tg bb (sm _ ((V.laws.power_spec _ _).mpr
    (fun _ h => h))) cut.1
  intro i iw
  by_cases iq : V.mem i q
  · exact xs _ iq
  rw [map_at cut.1 (cut.2.2 _ iw iq)]
  exact fun _ h => (V.laws.empty_spec _ h).elim

theorem value_unique {Low Small e i x y : V.obj}
    (tr : V.isTrans Low) (xl : V.mem x Low) (yl : V.mem y Low)
    (rx : ReadValue V Low Small V.empty V.one e i x)
    (ry : ReadValue V Low Small V.empty V.one e i y) : x = y := by
  apply V.laws.ext
  intro z
  constructor
  · intro zx
    have zl := tr _ xl _ zx
    exact (ry _ zl).mpr ((rx _ zl).mp zx)
  · intro zy
    have zl := tr _ yl _ zy
    exact (rx _ zl).mpr ((ry _ zl).mp zy)

theorem stack_unique {Low Small e a a' : V.obj}
    (tr : V.isTrans Low) (x : Packs V Low Small e a) (y : Packs V Low Small e a') :
    a = a' := by
  have eq (i) (iw : V.mem i V.omega) :=
    value_unique tr (x.1.2 _ iw).1 (y.1.2 _ iw).1 (x.2 _ iw) (y.2 _ iw)
  apply V.laws.ext
  intro z
  constructor
  · intro zx
    obtain ⟨i,iw,rfl⟩ := x.1.1 _ zx
    rw [eq _ iw]
    exact (y.1.2 _ iw).2
  · intro zy
    obtain ⟨i,iw,rfl⟩ := y.1.1 _ zy
    rw [← eq _ iw]
    exact (x.1.2 _ iw).2

end IU13B1.RankClock.Rule5.Scope
