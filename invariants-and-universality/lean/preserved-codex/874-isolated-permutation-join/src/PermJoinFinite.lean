import PermJoinBound
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
open IU16410 Classical
noncomputable section
universe u
namespace IU874.PermJoin
variable {M : Sets.{u}} (z : ZF M)
variable {C I J a b G H U K L δ F Q X Y P W R S Z E d f : M.obj}
variable {x y g h q r w o p t : M.obj}

open IU823FO
variable {j i x' : M.obj}

/-- The elementary register-program facts used by finite aggregation.
All three clauses use the original machine predicate. The last clause concerns
one fixed pair of oracles, with the actual bit-by-bit interleaving graph. -/
structure MachineLaws (M : Sets.{u}) (C d : M.obj) : Prop where
  refl : ∀ x, M.mem x C → red M x x
  trans : ∀ {x y w}, M.mem x C → M.mem y C → M.mem w C → red M x y → red M y w → red M x w
  pair : ∀ {x y w}, M.mem x C → M.mem y C → join M C d x y w →
    ∀ t, M.mem t C → (red M w t ↔ red M x t ∧ red M y t)

theorem transfer_upper (ml : MachineLaws M C d) (hb : M.Map b J C) (hu : M.sub U I)
    (hx : tuple M C I x) (hj : M.mem j J)
    (h : Upper M C b U δ x j w) (mt : M.mem t C) (e : red M w t) :
    Upper M C b U δ x j t := by
  refine ⟨mt,ml.trans (hb.2 _ hj).1 h.1 mt h.2.1 e,?_⟩
  intro i m a v mv
  obtain ⟨_,_,q⟩ := hx.2 i (hu i m)
  exact ml.trans ((q v).mp mv).1 h.1 mt (h.2.2 i m a v mv) e

theorem block_degree (ml : MachineLaws M C d) (hb : M.Map b J C) (hu : M.sub U I)
    (hx : tuple M C I x) (hj : M.mem j J) (h : Least M C b U δ x j w)
    (p : Block M C b U δ x j t) : deg M C t := by
  refine ⟨w,h.1.1,fun v => ?_⟩
  rw [p v]
  refine ⟨fun a => ⟨a.1.1,h.2 v a.1,a.2 _ h.1⟩,?_⟩
  rintro ⟨m,e,k⟩
  exact ⟨transfer_upper ml hb hu hx hj h.1 m e,fun u a => ml.trans m h.1.1 a.1 k (h.2 u a)⟩

include z
theorem finite_least (hc : maps M M.omega M.two C) (dd : doubling M d)
    (ml : MachineLaws M C d) (cr : CodesRed M C R)
    (hi : KF M I) (hb : M.Map b J C) (hu : M.sub U I)
    (hd : M.Map δ U K) (hx : tuple M C I x) (hj : M.mem j J) :
    ∃ w, Least M C b U δ x j w := by
  let B := Link.carrier z
  let P (A) := ∃ w, MinTest M C R b A δ x j w
  have link (A) (m : M.sub A U) (w) :
      MinTest M C R b A δ x j w ↔ Least M C b A δ x j w := by
    obtain ⟨γ,hγ,e⟩ := z.restrict hd m (fun i a => (hd.2 _ (m i a)).1)
    have tst (v) : Test M C R b A δ x j v ↔ Test M C R b A γ x j v := by
      apply and_congr_right
      intro _
      apply and_congr_right
      intro _
      apply forall_congr'
      intro i
      apply forall_congr'
      intro a
      rw [z.graph_iff hd (m i a),z.graph_iff hγ a,e _ a]
    have q := min_iff z cr hb (fun i a => hu _ (m i a)) hγ hx hj w
    unfold MinTest at *
    simp only [tst]
    rw [q]
    have k (v) : Upper M C b A γ x j v ↔ Upper M C b A δ x j v := by
      apply and_congr_right
      intro _
      apply and_congr_right
      intro _
      apply forall_congr'
      intro i
      apply forall_congr'
      intro a
      rw [e _ a]
    unfold Least
    simp only [k]
  have dp : D (base B) P := D.ex (dMin C R b δ (V.root B).up
    (V.const x) (V.const j) (V.last _))
  have start : P M.empty := by
    have c := (hb.2 _ hj).1
    refine ⟨_,(link _ (fun i t => False.elim (z.empty_spec i t)) (M.app b j)).mpr ?_⟩
    exact ⟨⟨c,ml.refl _ c,fun i t => False.elim (z.empty_spec i t)⟩,fun _ m => m.2.1⟩
  have step (A i E) (s : M.sub A U) (ih : P A) (m : M.mem i U) (_ : ¬ M.mem i A)
      (build : Build M A i E) : P E := by
    have sub : M.sub E U := fun v t => ((build v).mp t).elim (s v) (fun e => e.symm ▸ m)
    obtain ⟨w,hw⟩ := ih
    have q := (link A s w).mp hw
    have back (v) (a : Upper M C b E δ x j v) : Upper M C b A δ x j v :=
      ⟨a.1,a.2.1,fun k n => a.2.2 k ((build _).mpr (.inl n))⟩
    by_cases eq : M.app δ i = j
    · obtain ⟨r,rc,t⟩ := hx.2 i (hu i m)
      obtain ⟨u,au⟩ := z.join_exists hc dd q.1.1 rc
      have k := ml.pair q.1.1 rc au
      have v := (k _ au.1).mp (ml.refl _ au.1)
      have wa := transfer_upper ml hb (fun i a => hu _ (s i a)) hx hj q.1 au.1 v.1
      refine ⟨u,(link E sub u).mpr ⟨⟨au.1,wa.2.1,?_⟩,?_⟩⟩
      · intro l lm e a ma
        rcases (build l).mp lm with f|rfl
        · exact wa.2.2 l f e a ma
        · have h := (t a).mp ma
          exact ml.trans h.1 rc au.1 h.2.2 v.2
      · intro a ma
        exact (k a ma.1).mpr ⟨q.2 _ (back _ ma),ma.2.2 i ((build _).mpr (.inr rfl)) eq r
          ((t r).mpr ⟨rc,ml.refl _ rc,ml.refl _ rc⟩)⟩
    · refine ⟨w,(link E sub w).mpr ⟨⟨q.1.1,q.1.2.1,?_⟩,fun v t => q.2 v (back v t)⟩⟩
      intro k n e
      rcases (build k).mp n with a|rfl
      · exact q.1.2.2 k a e
      · exact False.elim (eq e)
  obtain ⟨w,h⟩ := internal_induction z (z.restricted_KF hi hu) dp start step
  exact ⟨w,(link U (fun _ t => t) _).mp h⟩

end IU874.PermJoin
