import IU13BNativeRule5DeriveSigned
import IU13BNativeRule5ScopedPacket
import IU13BNativeRule5Frame

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}


theorem derive_scoped_rank {δ H Ambient i : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H)
    (tr : V.isTrans Ambient) (inc : V.sub (V.app H δ) Ambient) (id : V.mem i δ) :
    V.mem (V.app H i) Ambient ∧ Scope.ScopedRank V Ambient i (V.app H i) := by
  have lim := inaccessible_no_last_rank d
  have fd : V.mem (nativeRankFour V i) δ := lim _ (lim _ (lim _ (lim _ id)))
  have small : V.sub (V.app H (nativeRankFour V i)) Ambient :=
    fun x hx => inc _ (h.mono d.1.1 (at_top _ _) fd x hx)
  obtain ⟨R,r,ru,_,su,yu,rm,eq⟩ :=
    native_small_actual_rank_witness d.1.1 h (below_top fd) small
  refine ⟨inc _ ((h.2 _ (at_top _ _) _).mpr ⟨i,id,fun _ x => x⟩),R,ru,
    native_scoped_levels_realizes tr su yu rm (ord_mem d.1.1 id) r,?_⟩
  rw [← eq]
  exact (rm.2 _ (at_top _ _)).2

theorem derive_base_rank {θ Tower β : V.obj} (o : V.Ordinal θ) (w : levels V θ Tower)
    (scope : V.mem (V.succ β) (V.succ θ)) :
    Scope.BaseRank V (V.app Tower (V.succ β)) (V.app Tower β) β := by
  have bθ := below_top (below_le o scope (at_top _ _))
  exact ⟨fun _ _ => (native_inside_value_iff o w scope).symm,
    fun _ _ hb => w.ordinals o bθ _ hb,ordinal_outside_own_rank o w bθ⟩

theorem derive_numerals (V : ZFCModel.{0}) (Ambient : V.obj) :
    Scope.Numerals V Ambient V.empty V.one V.two (derivedTag V 3) (derivedTag V 4)
      (derivedTag V 5) (derivedTag V 6) (derivedTag V 7) := by
  have next (n) : ScopedNext V Ambient (derivedTag V n) (derivedTag V (n+1)) :=
    fun _ _ => V.mem_succ _ _
  exact ⟨fun _ z => (V.laws.empty_spec _ z).elim,
    next 0,next 1,next 2,next 3,next 4,next 5,next 6⟩

/-- A consequence of the selected support, retaining the requested
threshold and the lower type. The final quotient is a separate step. -/
def DerivedLowerAt (V : ZFCModel.{0})
    (Ambient δ H θ τ i α Signed L B E : V.obj) : Prop :=
  V.mem α Ambient ∧ V.mem E Ambient ∧ V.mem E (V.app H δ) ∧
  ScopedDeltaInside V Ambient δ E ∧ RankInaccessibleAt V Ambient α ∧
  V.mem (V.app H α) Ambient ∧ Scope.ScopedRank V Ambient α (V.app H α) ∧
  V.mem (V.app H τ) Ambient ∧ Scope.ScopedRank V Ambient τ (V.app H τ) ∧
  V.mem (V.app H i) Ambient ∧ Scope.ScopedRank V Ambient i (V.app H i) ∧
  V.sub (V.app L τ) (V.app H α) ∧ V.sub (V.app L i) (V.app H α) ∧
  DerivedSignedStrength V Ambient δ H θ τ α Signed L B E

/-- Moving rank version consuming the exact free-slot restrictions
returned by the historical bank selection. -/
theorem derive_moving_lower
    {δ H θ Tower β Ambient τ Signed Raw Names Pack Pool L Lq B S a Truth Cut R P Free q : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H)
    (o : V.Ordinal θ) (w : levels V θ Tower)
    (scope : V.mem (V.succ β) (V.succ θ)) (db : V.mem δ β)
    (upper : Ambient = V.app Tower (V.succ β))
    (td : V.mem τ δ) (raw : V.sub Raw (V.app H τ))
    (sub : V.sub R Raw) (prod : V.Product R Names P)
    (names : ∀ m, V.mem m Names → ∃ D, V.sub D V.omega ∧ V.Map m D Pool)
    (full : ∀ i, V.mem i δ → ∀ p, V.mem p (V.app L i) ↔
      V.mem p Pack ∧ ordinaryFrozenLanguagePair V (V.app H i) i p)
    (cut : ∀ p, V.mem p P ↔ V.mem p Pack ∧ Rule5FreeInPrefix V Free p q)
    (agree : ∀ i, V.mem i δ → ∀ p, V.mem p (V.app Lq i) ↔
      V.mem p (V.app L i) ∧ Rule5FreeInPrefix V Free p q)
    (types : ∀ i, V.mem i δ → typeTruth V (V.app Lq i) S a (V.app B i))
    (rows : ∀ p i, V.mem (V.ordered p i) Truth ↔
      V.mem i δ ∧ V.mem p (V.app Lq i) ∧ V.atPair S p a)
    (tags : FrozenTags V Cut Truth V.empty V.one Signed)
    {i α : V.obj} (ia : V.mem i α) (ad : V.mem α δ) (ta : V.mem τ α) (ha : Inaccessible V α)
    (cd : V.mem (derivedCutoff V α) δ)
    (st : Strength V δ Signed τ (derivedCutoff V α)) :
    ∃ E, DerivedLowerAt V Ambient δ H θ τ i α Signed Lq B E := by
  subst Ambient
  have dθ := below_le o scope (below_top db)
  have tr := w.trans o scope
  have incl : V.sub (V.app H δ) (V.app Tower (V.succ β)) := by
    rw [← w.agree h o (below_top dθ) (at_top _ _)]
    exact w.mono o scope (below_top db)
  have od := d.1.1
  obtain ⟨W,wt⟩ := h.restrict od td
  have raw' : V.sub R (V.app W τ) := by
    rw [← h.agree wt od (below_top td) (at_top _ _)]
    exact fun _ x => raw _ (sub _ x)
  have lang (k) (kd : V.mem k δ) (p) : V.mem p (V.app Lq k) ↔
      V.mem p P ∧ ordinaryFrozenLanguagePair V (V.app H k) k p := by
    rw [agree _ kd,full _ kd,cut]
    exact ⟨fun ⟨⟨x,y⟩,z⟩ => ⟨⟨x,z⟩,y⟩,fun ⟨⟨x,y⟩,z⟩ => ⟨⟨x,z⟩,y⟩⟩
  obtain ⟨E,er,eu,delta,ina,str⟩ :=
    derive_signed_strength d h tr incl o dθ td wt ad ta ha cd st raw' prod names lang types rows tags
  obtain ⟨A,wa⟩ := h.restrict od ad
  have fits := derive_registered_packet_bound od h td wt ad ta ha wa raw' prod names lang
  rw [← h.agree wa od (below_top ad) (at_top _ _)] at fits
  obtain ⟨ar,ra⟩ := derive_scoped_rank d h tr incl ad
  obtain ⟨kr,rk⟩ := derive_scoped_rank d h tr incl td
  obtain ⟨ir,ri⟩ := derive_scoped_rank d h tr incl (od.1 _ ad _ ia)
  exact ⟨E,incl _ (h.ordinals od (at_top _ _) _ ad),eu,er,delta,ina,ar,ra,kr,rk,ir,ri,
    fits _ ta,fits _ ia,str⟩

end IU13B1.RankClock.Rule5
