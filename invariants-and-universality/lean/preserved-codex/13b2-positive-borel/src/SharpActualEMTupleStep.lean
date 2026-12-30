import SharpActualEMTupleMin
import SharpActualEMTupleDef
import SharpActualEMTupleAssign
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B γ U C S n s t z p q k i a b c : V.obj} {J : V.obj → Prop}

/-- Only one coordinate changes, strictly downwards. The other
coordinates may be on either side of the changed one. -/
def sharpEMFrameStep (V : ZFCModel.{0}) (B U C S : V.obj) (J : V.obj → Prop) :=
  ∀ i, J i → ∀ n, V.mem n V.omega → ∀ s t,
    sharpEMFrameLater V U J i n s → sharpEMFrameLater V U J i n t →
    ∀ k, V.mem k n → V.mem (V.app t k) (V.app s k) →
    (∀ h, V.mem h n → h ≠ k → V.app s h = V.app t h) →
    ∀ a b, V.Map a V.omega U → V.Map b V.omega U →
      (∀ h, V.mem h V.omega → sharpEMFrameVaries V B i n s t (V.app a h) (V.app b h)) →
      ∀ c, V.mem c C → (V.atPair S c a ↔ V.atPair S c b)

private theorem tupleExt (sm : V.Map s n U) (tm : V.Map t n U)
    (h : ∀ x, V.mem x n → V.app s x = V.app t x) : s = t := by
  apply V.laws.ext
  intro u
  constructor
  · intro us
    obtain ⟨x,xn,rfl⟩ := sm.1 _ us
    rw [h x xn]
    exact (tm.2 x xn).2
  · intro ut
    obtain ⟨x,xn,rfl⟩ := tm.1 _ ut
    rw [← h x xn]
    exact (sm.2 x xn).2

private theorem mixUnique (sm : V.Map p n U) (tm : V.Map q n U)
    (a : sharpEMTupleMix V n s z k p) (b : sharpEMTupleMix V n s z k q) : p = q := by
  apply tupleExt sm tm
  intro x xn
  by_cases xk : V.mem x k
  · exact ((a x xn).1 xk).trans ((b x xn).1 xk).symm
  · exact ((a x xn).2 xk).trans ((b x xn).2 xk).symm

/-- Internal induction via the least bad prefix, including internally
finite lengths not represented by any external natural number. -/
theorem sharp_actual_em_tuple_down
    (og : V.Ordinal γ) (bg : V.sub B γ)
    (om : ∀ x, J x → V.Ordinal x ∧ V.mem γ x)
    (step : sharpEMFrameStep V B U C S J)
    (ji : J i) (nw : V.mem n V.omega)
    (ls : sharpEMFrameLater V U J i n s) (lz : sharpEMFrameLater V U J i n z)
    (le : ∀ h, V.mem h n → V.app z h = V.app s h ∨ V.mem (V.app z h) (V.app s h))
    (am : V.Map a V.omega U) (bm : V.Map b V.omega U)
    (ab : ∀ h, V.mem h V.omega → sharpEMFrameVaries V B i n s z (V.app a h) (V.app b h))
    (cc : V.mem c C) : V.atPair S c a ↔ V.atPair S c b := by
  have ord (x : V.obj) (hx : J x) := (om _ hx).1
  obtain ⟨D,read⟩ := sharp_actual_em_bad_mix ls.1 lz.1 am B i c S
  apply Classical.byContradiction
  intro bad
  have nd : V.mem n D := (read _).mpr ⟨(V.mem_succ _ _).mpr (.inr rfl),z,b,
    fun _ h => ⟨fun _ => rfl,fun nh => (nh h).elim⟩,⟨lz.1,bm,ab⟩,bad⟩
  obtain ⟨r,rd,mn⟩ := V.laws.foundation D (nonempty_set nd)
  obtain ⟨rn,p,d,rp,⟨pm,dm,ad⟩,fail⟩ := (read _).mp rd
  have rw' : V.mem r V.omega :=
    ((V.mem_succ _ _).mp rn).elim (V.omega_ord.1 _ nw _) (fun e => e.symm ▸ nw)
  obtain ⟨p',lp,mp⟩ := sharp_actual_em_tuple_mix ord nw ls lz le r (ord_mem V.omega_ord rw')
  have ep := mixUnique pm lp.1 rp mp
  subst p'
  rcases V.pred r rw' with rfl|⟨k,kw,rfl⟩
  · have e := tupleExt pm ls.1 (fun x xn => (rp x xn).2 (V.laws.empty_spec x))
    subst p
    exact fail (sharp_actual_em_tuple_same am dm ad ▸ Iff.rfl)
  · have kr : V.mem k (V.succ k) := (V.mem_succ _ _).mpr (.inr rfl)
    have kn : V.mem k n := ((V.mem_succ _ _).mp rn).elim
      (fun h => (ord_mem V.omega_ord nw).1 _ h _ kr) (fun e => e ▸ kr)
    obtain ⟨q,lq,mq⟩ := sharp_actual_em_tuple_mix ord nw ls lz le k (ord_mem V.omega_ord kw)
    obtain ⟨u,um,au,_⟩ := sharp_actual_em_tuple_assign og bg om ji nw ls lz lq am bm ab
    have before : V.atPair S c a ↔ V.atPair S c u := by
      apply Classical.byContradiction
      intro no
      exact mn _ kr ((read _).mpr ⟨(V.mem_succ _ _).mpr (.inl kn),q,u,mq,⟨lq.1,um,au⟩,no⟩)
    have ud := sharp_actual_em_tuple_chain og bg om ji nw ls lq lp am um dm au ad
    have other (h : V.obj) (hn : V.mem h n) (ne : h ≠ k) : V.app q h = V.app p h := by
      by_cases hk : V.mem h k
      · exact ((mq _ hn).1 hk).trans ((rp _ hn).1 ((V.mem_succ _ _).mpr (.inl hk))).symm
      · exact ((mq _ hn).2 hk).trans
          ((rp _ hn).2 (fun e => hk (((V.mem_succ _ _).mp e).resolve_right ne))).symm
    have change : V.app p k = V.app q k ∨ V.mem (V.app p k) (V.app q k) := by
      rw [(rp k kn).1 kr,(mq k kn).2 (not_self V k)]
      exact le k kn
    apply fail
    refine before.trans ?_
    rcases change with eq|lt
    · have e := tupleExt lq.1 lp.1 fun h hn => (Classical.em (h = k)).elim (fun he =>
        he.symm ▸ eq.symm) (other h hn)
      subst q
      rw [sharp_actual_em_tuple_same um dm ud]
    · exact step _ ji _ nw q p lq lp k kn lt other u d um dm ud c cc

theorem sharp_actual_em_tuple_steps
    (og : V.Ordinal γ) (bg : V.sub B γ)
    (om : ∀ x, J x → V.Ordinal x ∧ V.mem γ x) :
    sharpEMFrameGood V B U C S J ↔ sharpEMFrameStep V B U C S J := by
  refine ⟨fun good i ji n nw s t ls lt _ _ _ _ => good i ji n nw s t ls lt,?_⟩
  intro step i ji n nw s t ls lt a b am bm ab c cc
  obtain ⟨z,lz,low⟩ := sharp_actual_em_tuple_min (fun _ h => (om _ h).1) nw ls lt
  obtain ⟨d,dm,ad,bd⟩ := sharp_actual_em_tuple_assign og bg om ji nw ls lt lz am bm ab
  exact (sharp_actual_em_tuple_down og bg om step ji nw ls lz (fun h hn => (low h hn).2.1) am dm ad cc).trans
    (sharp_actual_em_tuple_down og bg om step ji nw lt lz (fun h hn => (low h hn).2.2) bm dm bd cc).symm

end IU13B2.Dyadic.InternalTree.Loom
