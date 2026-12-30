import SharpActualEMSilverTrials
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- Compose a tuple with an internal increasing list of positions.
The prescribed new base lies at or below its first selected value. -/
private theorem emRebaseLater {V : ZFCModel.{0}} {Y W i n s k m r b : V.obj}
    (ord : ∀ x, V.mem x Y → V.Ordinal x)
    (ls : sharpEMFrameLater V W (fun u => V.mem u Y) i n s)
    (kn : V.mem k n) (mw : V.mem m V.omega) (zero : V.mem V.empty m)
    (rm : V.Map r m n) (first : V.app r V.empty = k)
    (inc : ∀ a d, V.mem a m → V.mem d m → V.mem a d → V.mem (V.app r a) (V.app r d))
    (ob : V.Ordinal b) (lo : b = V.app s k ∨ V.mem b (V.app s k)) :
    ∃ u, sharpEMFrameLater V W (fun j => V.mem j Y) b m u ∧ V.app u V.empty = V.app s k ∧
      (∀ h, V.mem h m → V.app u h = V.app s (V.app r h)) ∧
      ∀ h, V.mem h m → h ≠ V.empty → V.mem k (V.app r h) := by
  obtain ⟨R,rel⟩ := V.relate m W (push r (V.env s))
    (fun t => ∃ l, V.atPair (t 2) (t 0) l ∧ V.atPair (t 3) l (t 1)) (by int16410)
  change V.Rel m W R (fun h x => ∃ l, V.atPair r h l ∧ V.atPair s l x) at rel
  obtain ⟨u,um,read⟩ := select rel (fun h hm => by
    obtain ⟨ln,hl⟩ := rm.2 _ hm
    obtain ⟨xw,lx⟩ := ls.1.2 _ ln
    exact ⟨_,xw,_,hl,lx⟩)
  have eq (h) (hm : V.mem h m) : V.app u h = V.app s (V.app r h) := by
    obtain ⟨l,hl,lx⟩ := read _ hm
    rw [map_at rm hl,map_at ls.1 lx]
  have start : V.app u V.empty = V.app s k := (eq _ zero).trans (congrArg (V.app s) first)
  have high (h) (hm : V.mem h m) (ne : h ≠ V.empty) : V.mem k (V.app r h) := by
    have eh : V.mem V.empty h := by
      rcases (ord_mem V.omega_ord mw).2.2 _ _ hm zero with e|he|eh
      · exact (ne e).elim
      · exact (V.laws.empty_spec _ he).elim
      · exact eh
    exact first ▸ inc _ _ zero hm eh
  refine ⟨u,⟨um,?_,?_⟩,start,eq,high⟩
  · intro h hm
    have rn := (rm.2 _ hm).1
    have name := (ls.2.1 _ rn).1
    rw [eq _ hm]
    refine ⟨name,?_⟩
    have later : b = V.app s (V.app r h) ∨ V.mem b (V.app s (V.app r h)) := by
      by_cases e : h = V.empty
      · rw [e,first]
        exact lo
      have lt := ls.2.2 _ _ kn rn (high _ hm e)
      exact .inr (lo.elim (fun a => a.symm ▸ lt) ((ord _ name).1 _ lt _))
    intro before
    rcases later with e|after
    · exact IU16410.not_self V _ (e ▸ before)
    · exact IU16410.not_self V _ (ob.1 _ before _ after)
  · intro a d am dm ad
    rw [eq _ am,eq _ dm]
    exact ls.2.2 _ _ (rm.2 _ am).1 (rm.2 _ dm).1 (inc _ _ am dm ad)

/-- Move the changed coordinate to position zero and take its lower
value as the new base. Earlier coordinates become fixed parameters,
and the supplied suffix enumeration retains every later coordinate. -/
theorem sharp_actual_em_rebase {V : ZFCModel.{0}} {A Y W i n s t k m r : V.obj}
    (ord : ∀ x, V.mem x Y → V.Ordinal x) (iy : V.mem i Y) (nw : V.mem n V.omega)
    (ls : sharpEMFrameLater V W (fun u => V.mem u Y) i n s)
    (lt : sharpEMFrameLater V W (fun u => V.mem u Y) i n t)
    (kn : V.mem k n) (down : V.mem (V.app t k) (V.app s k))
    (other : ∀ h, V.mem h n → h ≠ k → V.app s h = V.app t h)
    (mw : V.mem m V.omega) (zero : V.mem V.empty m) (rm : V.Map r m n)
    (first : V.app r V.empty = k)
    (inc : ∀ a b, V.mem a m → V.mem b m → V.mem a b → V.mem (V.app r a) (V.app r b))
    (onto : ∀ h, V.mem h n → ¬ V.mem h k → ∃ u, V.mem u m ∧ V.app r u = h) :
    ∃ u v, sharpEMFrameLater V W (fun j => V.mem j Y) (V.app t k) m u ∧
      sharpEMFrameLater V W (fun j => V.mem j Y) (V.app t k) m v ∧
      V.app u V.empty = V.app s k ∧ V.app v V.empty = V.app t k ∧
      (∀ h, V.mem h m → h ≠ V.empty → V.app u h = V.app v h) ∧
      ∀ x y, sharpEMFrameVaries V A i n s t x y →
        sharpEMFrameVaries V A (V.app t k) m u v x y := by
  have base := lt.2.1 _ kn
  have ob := ord _ base.1
  have sub : V.sub i (V.app t k) := by
    rcases sharp_actual_em_receiver_compare (ord i iy) ob with e|ib|bi
    · exact fun _ xi => e ▸ xi
    · exact ob.1 _ ib
    · exact (base.2 bi).elim
  obtain ⟨u,lu,us,ur,high⟩ := emRebaseLater ord ls kn mw zero rm first inc ob (.inr down)
  obtain ⟨v,lv,vt,vr,_⟩ := emRebaseLater ord lt kn mw zero rm first inc ob (.inl rfl)
  refine ⟨u,v,lu,lv,us,vt,?_,?_⟩
  · intro h hm ne
    have nk : V.app r h ≠ k := fun e => IU16410.not_self V _ (e ▸ high h hm ne)
    exact (ur h hm).trans ((other _ (rm.2 _ hm).1 nk).trans (vr h hm).symm)
  intro x y vary
  rcases vary with ⟨xy,fx⟩|⟨h,hn,sx,ty⟩
  · exact .inl ⟨xy,fx.imp_right (sub x)⟩
  by_cases hk : V.mem h k
  · have ne : h ≠ k := fun e => IU16410.not_self V _ (e ▸ hk)
    have xy := sx.symm.trans ((other h hn ne).trans ty)
    have below := lt.2.2 _ _ ((ord_mem V.omega_ord nw).1 _ kn _ hk) kn hk
    exact .inl ⟨xy,.inr ((ty.trans xy.symm) ▸ below)⟩
  obtain ⟨l,lm,lh⟩ := onto _ hn hk
  exact .inr ⟨l,lm,(ur _ lm).trans ((congrArg (V.app s) lh).trans sx),
    (vr _ lm).trans ((congrArg (V.app t) lh).trans ty)⟩

end IU13B2.Dyadic.InternalTree.Loom
