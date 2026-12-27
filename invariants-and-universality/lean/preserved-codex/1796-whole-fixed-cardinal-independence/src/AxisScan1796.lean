import AxisGroup1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {G H : GroupCode M} {W a F n q u l x w i : M.obj}

theorem pred_lt (hn : M.mem n M.omega) (t : M.mem (M.succ i) (M.succ n)) : M.mem i n := by
  have e : M.mem i (M.succ i) := (M.mem_succ _ _).mpr (.inr rfl)
  rcases (M.mem_succ _ _).mp t with b|b
  · exact M.omega_ord.2.1 _ hn _ b _ e
  exact b ▸ e

def Passed (M : ZFCModel.{0}) (i q w : M.obj) := ∃ j, M.mem j i ∧ M.atPair q j w

/-- Internal induction on a product of distinct coordinate vectors.
    No abelian law is needed. -/
theorem basis_scan (p : BasisGroup G H W a F)
    (hn : M.mem n M.omega) (m : M.Map q n W) (h : M.InjOn q n)
    (ml : M.Map l n H.carrier) (e : ∀ j, M.mem j n → M.app l j = M.app F (M.app q j))
    (s : WordScan H l n u) (hw : M.mem w W) :
    ∀ i, M.mem i M.omega → M.mem i (M.succ n) →
      (Passed M i q w → M.app (M.app u i) w = a) ∧
      (¬Passed M i q w → M.app (M.app u i) w = G.id) := by
  let pred (i : M.obj) := (Passed M i q w → M.app (M.app u i) w = a) ∧
      (¬Passed M i q w → M.app (M.app u i) w = G.id)
  let code (i : M.obj) := ∀ x z, M.atPair u i x → M.atPair x w z →
      (Passed M i q w → z = a) ∧ (¬Passed M i q w → z = G.id)
  have read (i) (hi : M.mem i (M.succ n)) : code i ↔ pred i := by
    refine ⟨fun b => b _ _ (s.map.2 _ hi).2 ((p.map _ (s.map.2 _ hi).1).2 _ hw).2,?_⟩
    intro b x z r d
    rw [← map_at s.map r] at d
    rw [← map_at (p.map _ (s.map.2 _ hi).1) d]
    exact b
  have start : pred M.empty := by
    exact ⟨fun ⟨j,hj,_⟩ => (M.laws.empty_spec _ hj).elim,fun _ => by rw [s.start,p.unit _ hw]⟩
  have step (j) (hj : M.mem j n) (prev : pred j) : pred (M.succ j) := by
    have r := (s.map.2 j ((M.mem_succ _ _).mpr (.inl hj))).1
    have y := (m.2 _ hj).1
    have eq : M.app (M.app u (M.succ j)) w =
        G.prod (M.app (M.app u j) w) (M.app (M.app F (M.app q j)) w) := by
      rw [s.step _ hj,p.mul _ _ r (ml.2 _ hj).1 _ hw,e _ hj]
    by_cases b : w = M.app q j
    · have no : ¬ Passed M j q w := by
        rintro ⟨k,hk,d⟩
        have t := h k j (M.omega_ord.2.1 _ hn _ hj _ hk) hj ((map_at m d).trans b)
        exact not_self _ _ (t ▸ hk)
      have yes : Passed M (M.succ j) q w :=
        ⟨j,(M.mem_succ _ _).mpr (.inr rfl),b.symm ▸ (m.2 _ hj).2⟩
      refine ⟨fun _ => ?_,fun f => (f yes).elim⟩
      rw [eq,prev.2 no,GroupCode.prod,(G.unit_law _ ((p.map _ (p.axes.2 _ y).1).2 _ hw).1).1,b,p.diag _ y]
    have iff : Passed M (M.succ j) q w ↔ Passed M j q w := by
      constructor
      · rintro ⟨k,hk,d⟩
        rcases (M.mem_succ _ _).mp hk with v|rfl
        · exact ⟨_,v,d⟩
        exact (b (map_at m d).symm).elim
      exact fun ⟨k,hk,d⟩ => ⟨k,(M.mem_succ _ _).mpr (.inl hk),d⟩
    unfold pred
    rw [eq,p.off _ _ y hw b,GroupCode.prod,(G.unit_law _ ((p.map _ r).2 _ hw).1).2,iff]
    exact prev
  have all : ∀ i, M.mem i M.omega → M.mem i (M.succ n) → code i := by
    refine M.induct (push (M.succ n) (push u (push w (push q (push a (M.env G.id))))))
      (fun b => M.mem (b 0) (b 1) → ∀ x z, M.atPair (b 2) (b 0) x → M.atPair x (b 3) z →
        (Passed M (b 0) (b 4) (b 3) → z = b 5) ∧ (¬Passed M (b 0) (b 4) (b 3) → z = b 6))
      (by unfold Passed; sets16410) (fun k => (read _ k).mpr start) ?_
    intro j _ ih hj
    have jn := pred_lt hn hj
    have i := (M.mem_succ _ _).mpr (.inl jn)
    exact (read _ hj).mpr (step j jn ((read _ i).mp (ih i)))
  exact fun i hi b => (read _ b).mp (all i hi b)

theorem basis_value (p : BasisGroup G H W a F)
    (hn : M.mem n M.omega) (m : M.Map q n W) (h : M.InjOn q n)
    (ml : M.Map l n H.carrier) (e : ∀ j, M.mem j n → M.app l j = M.app F (M.app q j))
    (s : WordValue H l n x) (hw : M.mem w W) :
    (Passed M n q w → M.app x w = a) ∧ (¬Passed M n q w → M.app x w = G.id) := by
  obtain ⟨u,b,k⟩ := s
  have z := basis_scan p hn m h ml e b hw n hn (pair_domain b.map k).1
  rw [map_at b.map k] at z
  exact z

end IU1796.Lower
