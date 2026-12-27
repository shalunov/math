import CohenDomination1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

/-- An edge is an ordered pair of an injective tuple and its ordinal rank.
    We allow repeated singleton tuples during induction. -/
def Ranked (M : ZFCModel.{0}) (K μ n E : M.obj) :=
  (∃ a, M.mem a K ∧ M.AtMost E a) ∧
  (∀ e, M.mem e E → ∃ r b, e = M.ordered r b ∧ (M.Map r n K ∧ M.InjOn r n) ∧ M.mem b μ) ∧
  (∀ r b t c x y, M.atPair E r b → M.atPair E t c →
    (∃ i, M.atPair r i x) → (∃ i, M.atPair t i x) →
    (∃ i, M.atPair r i y) → (∃ i, M.atPair t i y) →
      x = y ∨ (r = t ∧ b = c)) ∧
  (∀ f, M.Map f K μ → ∃ r b, M.atPair E r b ∧
    ∀ i x v, M.atPair r i x → M.atPair f x v → M.mem v b)

theorem ranked_formula (M : ZFCModel.{0}) (k u n e : Nat) :
    M.D (fun s => Ranked M (s k) (s u) (s n) (s e)) := by
  unfold Ranked
  sets16410

variable {n E r b : M.obj}

theorem Ranked.row (h : Ranked M M.K M.omegaOne n E) (a : M.atPair E r b) :
    (M.Map r n M.K ∧ M.InjOn r n) ∧ M.mem b M.omegaOne := by
  obtain ⟨t,c,u,v,w⟩ := h.2.1 _ a
  obtain ⟨rfl,rfl⟩ := ordered_inj u
  exact ⟨v,w⟩

theorem Ranked.high (h : Ranked M M.K M.omegaOne n E) {f : M.obj}
    (a : M.Map f M.K M.omegaOne) :
    ∃ r b, M.atPair E r b ∧ ∀ i, M.mem i n → M.mem (M.app f (M.app r i)) b := by
  obtain ⟨r,b,e,u⟩ := h.2.2.2 _ a
  have m := (h.row e).1.1
  exact ⟨r,b,e,fun _ hi => u _ _ _ (m.2 _ hi).2 (a.2 _ (m.2 _ hi).1).2⟩

theorem singleton_read (M : ZFCModel.{0}) (x y : M.obj) :
    M.mem x (M.singleton y) ↔ x = y :=
  (M.laws.pair_spec _ _ _).trans ⟨fun h => h.elim id id, Or.inl⟩

theorem single_bound {z a A : M.obj} (ha : M.mem a A) : M.AtMost (M.singleton z) A := by
  obtain ⟨r,h⟩ := M.relate (M.singleton z) A (M.env a) (fun s => s 1 = s 2) (by sets16410)
  exact disjoint_codes h (fun _ _ => ⟨_,ha,rfl⟩) (fun _ _ _ u v _ _ _ =>
    ((singleton_read M _ _).mp u).trans ((singleton_read M _ _).mp v).symm)

theorem rank_zero (M : ZFCModel.{0}) : ∃ E, Ranked M M.K M.omegaOne M.empty E := by
  let a := M.ordered M.empty M.omega
  have t : M.Map M.empty M.empty M.K ∧ M.InjOn M.empty M.empty :=
    ⟨⟨fun _ e => (M.laws.empty_spec _ e).elim,fun _ e => (M.laws.empty_spec _ e).elim⟩,
      fun _ _ e => (M.laws.empty_spec _ e).elim⟩
  refine ⟨M.singleton a, (omega_below M).mono (single_bound M.laws.infinity.1.1),?_,?_,?_⟩
  · intro z hz
    exact ⟨_,_,(singleton_read M _ _).mp hz,t,M.laws.omegaOne_spec.2.1⟩
  · intro r b s c x y u v _ _ _ _
    exact .inr (ordered_inj (((singleton_read M _ _).mp u).trans
      ((singleton_read M _ _).mp v).symm))
  exact fun _ _ => ⟨M.empty,M.omega,(singleton_read M _ _).mpr rfl,
    fun _ _ _ w => (M.laws.empty_spec _ w).elim⟩

end IU1796.Lower
