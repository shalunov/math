import CoordinateMaps1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

theorem le_radius {q r u : Radius M} (a : q.le r) (b : r.le u) : q.le u := by
  apply Classical.byContradiction
  intro no
  have lt := cost_lt_of_radius_lt u q ((radius_le_total _ _).resolve_right no) no
  obtain ⟨P,Q,p,t,_,notle⟩ := cost_lt_upper u.numNat u.denNat q r a lt
  obtain ⟨A,B,c,d,le⟩ := b
  have e := M.laws.ext A Q fun z => (c z).trans (t z).symm
  have f := M.laws.ext B P fun z => (d z).trans (p z).symm
  subst A B
  exact notle le

theorem radius_self (q : Radius M) : q.le q := (radius_le_total q q).elim id id

/-- Internal finite induction on a bounded family of tests, allowing
    nonstandard supports. It suffices to merge one new constraint into
    any already successful rational bound. -/
theorem finite_tests {S U r : M.obj} {P : M.obj → M.obj → Prop} (fin : FiniteSet M S)
    (rel : M.Rel S U r P) (start : ∃ u, M.mem u U)
    (merge : ∀ x u, M.mem x S → M.mem u U →
      ∃ v, M.mem v U ∧ P x v ∧ ∀ y, M.mem y S → P y u → P y v) :
    ∃ v, M.mem v U ∧ ∀ y, M.mem y S → P y v := by
  let ok n := ∀ A, M.sub A S → M.AtMost A n → ∃ u, M.mem u U ∧ ∀ y, M.mem y A → M.atPair r y u
  have all : ∀ n, M.mem n M.omega → ok n := by
    refine M.induct (push S (push U (M.env r)))
      (fun s => ∀ A, M.sub A (s 1) → M.AtMost A (s 0) → ∃ u, M.mem u (s 2) ∧
        ∀ y, M.mem y A → M.atPair (s 3) y u) (by sets16410) ?_ ?_
    · change ok M.empty
      rintro A _ ⟨_,m,_⟩
      obtain ⟨_,hu⟩ := start
      exact ⟨_,hu,fun _ h => (M.laws.empty_spec _ (m.2 _ h).1).elim⟩
    · intro n _ ih
      change ok n at ih
      change ok (M.succ n)
      intro A sub cap
      by_cases empty : A = M.empty
      · subst A
        obtain ⟨_,hu⟩ := start
        exact ⟨_,hu,fun _ h => (M.laws.empty_spec _ h).elim⟩
      obtain ⟨x,hx,_⟩ := M.laws.foundation A empty
      obtain ⟨B,c⟩ := M.cut A (M.env x) (fun s => s 0 ≠ s 1) (by sets16410)
      change ∀ y, M.mem y B ↔ M.mem y A ∧ y ≠ x at c
      have bs : M.sub B A := fun _ h => ((c _).mp h).1
      obtain ⟨u,hu,hit⟩ := ih B (fun _ h => sub _ (bs _ h))
        (delete_bound cap hx bs (fun h => ((c _).mp h).2 rfl))
      obtain ⟨v,hv,p,carry⟩ := merge _ _ (sub _ hx) hu
      refine ⟨v,hv,fun y hy => (rel.2 _ _ (sub _ hy) hv).mpr ?_⟩
      by_cases e : y = x
      · exact e.symm ▸ p
      · exact carry _ (sub _ hy) ((rel.2 _ _ (sub _ hy) hu).mp (hit _ ((c _).mpr ⟨hy,e⟩)))
  obtain ⟨n,hn,e⟩ := fin
  obtain ⟨u,hu,b⟩ := all _ hn S (fun _ h => h) (small_of_equinum e)
  exact ⟨u,hu,fun y hy => (rel.2 _ _ hy hu).mp (b _ hy)⟩

theorem small_fraction_set {Q : M.obj} (h : Fractions M Q) (q : Radius M) :
    ∃ U, (∃ u, M.mem u U) ∧ ∀ u, M.mem u U ↔ ∃ r : Radius M, frac r = u ∧ r.le q ∧ ¬q.le r := by
  obtain ⟨U,c⟩ := M.cut Q (M.env (frac q))
    (fun s => Below M (s 0) (s 1) ∧ ¬Below M (s 1) (s 0))
    (by apply D.both; apply dBelow; apply D.neg; apply dBelow)
  have read (u) : M.mem u U ↔ ∃ r : Radius M, frac r = u ∧ r.le q ∧ ¬q.le r := by
    constructor
    · intro hu
      obtain ⟨m,p,n⟩ := (c _).mp hu
      obtain ⟨r,rfl⟩ := (h _).mp m
      exact ⟨r,rfl,below_iff.mp p,fun v => n (below_iff.mpr v)⟩
    · rintro ⟨r,rfl,p,n⟩
      exact (c _).mpr ⟨h.has r,below_iff.mpr p,fun v => n (below_iff.mp v)⟩
  obtain ⟨_,D⟩ := dyadic_denominators (M := M)
  obtain ⟨j,hj,_,lt,no⟩ := dyadic_radius_coinitial D M.laws.infinity.1.1 q
  exact ⟨U,⟨_,(read _).mpr ⟨_,rfl,lt,no⟩⟩,read⟩

end IU1796.Ground
