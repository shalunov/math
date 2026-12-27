import DyaSecond
/-! Finite covering and finite separation in an arbitrary membership model. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic
variable {V : ZFCModel.{0}}


variable {A B R X n : V.obj}

theorem union_iff (V : ZFCModel.{0}) (A B x : V.obj) :
    V.mem x (V.sUnion (V.pair A B)) ↔ V.mem x A ∨ V.mem x B := by
  rw [V.laws.union_spec]
  constructor
  · rintro ⟨z,h,t⟩
    rcases (V.laws.pair_spec _ _ _).mp h with rfl|rfl
    · exact .inl t
    · exact .inr t
  · rintro (t|t)
    · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),t⟩
    · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),t⟩

theorem finite_cover (fin : FiniteSet V A)
    (cover : ∀ y, V.mem y B → ∃ x, V.mem x A ∧ V.atPair R x y)
    (small : ∀ x, V.mem x A → ∀ U, (∀ y, V.mem y U ↔ V.mem y B ∧ V.atPair R x y) →
      FiniteSet V U) : FiniteSet V B := by
  obtain ⟨K,hK⟩ := V.cut (V.power A) (push B (push V.omega (V.env R)))
    (fun s => ∃ D, (∃ n, V.mem n (s 2) ∧ V.Equinum D n) ∧
      ∀ x y, V.mem x (s 0) → V.mem y (s 1) → V.atPair (s 3) x y → V.mem y D)
    (by sets16410)
  change ∀ U, V.mem U K ↔ V.mem U (V.power A) ∧ ∃ D, FiniteSet V D ∧
    ∀ x y, V.mem x U → V.mem y B → V.atPair R x y → V.mem y D at hK
  have init := (hK V.empty).mpr ⟨(V.laws.power_spec _ _).mpr
    (fun i t => (V.laws.empty_spec i t).elim),_,empty_finite V,
    fun x _ t => (V.laws.empty_spec x t).elim⟩
  have step (U x) (hu : V.mem U K) (hx : V.mem x A) : V.mem (V.adjoin U x) K := by
    obtain ⟨d,D,hD,t⟩ := (hK _).mp hu
    obtain ⟨E,hE⟩ := V.cut B (push R (V.env x))
      (fun s => V.atPair (s 1) (s 2) (s 0)) (by int16410)
    refine (hK _).mpr ⟨(V.laws.power_spec _ _).mpr ?_,_,finite_union hD (small x hx E hE),?_⟩
    · exact fun i h => ((V.adjoin_iff _ _ _).mp h).elim
        ((V.laws.power_spec _ _).mp d i) (fun e => e.symm ▸ hx)
    · intro u y m p q
      apply (union_iff _ _ _ _).mpr
      rcases (V.adjoin_iff _ _ _).mp m with e|rfl
      · exact .inl (t _ _ e p q)
      · exact .inr ((hE y).mpr ⟨p,q⟩)
  obtain ⟨_,D,d,t⟩ := (hK A).mp (closed_finite init step (fun _ e => e) fin)
  refine finite_sub (B := D) ?_ d
  intro y hy
  obtain ⟨x,hx,p⟩ := cover _ hy
  exact t _ _ hx hy p

theorem one_fiber (ex : ∀ x y, V.mem x A → V.mem y A → x = y) : FiniteSet V A := by
  by_cases t : ∃ x, V.mem x A
  · obtain ⟨x,h⟩ := t
    exact finite_sub (B := V.adjoin V.empty x)
      (fun y hy => (V.adjoin_iff _ _ _).mpr (.inr (ex y x hy h))) (finite_add (empty_finite V))
  · exact finite_sub (B := V.empty) (fun i h => (t ⟨i,h⟩).elim) (empty_finite V)

theorem power_step {x : V.obj} (fa : FiniteSet V (V.power x)) :
    FiniteSet V (V.power (V.succ x)) := by
  obtain ⟨r,hr⟩ := V.relate (V.power x) (V.power (V.succ x)) (V.env x)
    (fun s => ∀ i, V.mem i (s 0) ↔ V.mem i (s 2) ∧ V.mem i (s 1)) (by int16410)
  change V.Rel (V.power x) (V.power (V.succ x)) r
    (fun y z => ∀ i, V.mem i y ↔ V.mem i x ∧ V.mem i z) at hr
  apply finite_cover (R := r) fa
  · intro z hz
    obtain ⟨y,hy,e⟩ := trace V z x
    exact ⟨y,hy,(hr.2 _ _ hy hz).mpr e⟩
  · intro y hy D hD
    refine finite_sub (B := V.adjoin (V.adjoin V.empty y) (V.adjoin y x)) ?_
      (finite_add (finite_add (empty_finite V)))
    intro z hz
    obtain ⟨w,e⟩ := (hD _).mp hz
    have p := (hr.2 _ _ hy w).mp e
    apply (V.adjoin_iff _ _ _).mpr
    by_cases t : V.mem x z
    · right
      apply V.laws.ext
      intro i
      rw [V.adjoin_iff,p]
      constructor
      · intro b
        rcases (V.mem_succ _ _).mp ((V.laws.power_spec _ _).mp w i b) with k|k
        · exact .inl ⟨k,b⟩
        · exact .inr k
      · exact fun h => h.elim And.right (fun u => u.symm ▸ t)
    · left
      apply (V.adjoin_iff _ _ _).mpr
      right
      apply V.laws.ext
      intro i
      rw [p]
      exact ⟨fun b => ⟨((V.mem_succ _ _).mp ((V.laws.power_spec _ _).mp w i b)).resolve_right
        (fun u => t (u ▸ b)),b⟩,And.right⟩

theorem finite_digits (h : V.mem n V.omega) : FiniteSet V (V.power n) := by
  let b (x : V.obj) := ∃ S, (∀ z, V.mem z S ↔ V.sub z x) ∧ FiniteSet V S
  have eq (x) : b x ↔ FiniteSet V (V.power x) := by
    constructor
    · rintro ⟨S,t,k⟩
      have m : S = V.power x := V.laws.ext _ _ fun z => (t z).trans (V.laws.power_spec _ _).symm
      exact m ▸ k
    · exact fun t => ⟨_,V.laws.power_spec _,t⟩
  apply (eq _).mp
  refine V.induct (V.env V.omega) (fun s => ∃ S, (∀ z, V.mem z S ↔ V.sub z (s 0)) ∧
    ∃ n, V.mem n (s 1) ∧ V.Equinum S n) (by sets16410) ?_ ?_ _ h
  · apply (eq _).mpr
    apply one_fiber
    intro x y hx hy
    exact V.laws.ext _ _ fun i => ⟨fun t => (V.laws.empty_spec i
      ((V.laws.power_spec _ _).mp hx i t)).elim,fun t => (V.laws.empty_spec i
      ((V.laws.power_spec _ _).mp hy i t)).elim⟩
  · exact fun m _ e => (eq _).mpr (power_step ((eq m).mp e))

theorem finite_max (h : FiniteSet V A) (a : V.sub A V.omega) :
    ∃ n, V.mem n V.omega ∧ V.sub A n := by
  obtain ⟨K,k⟩ := V.cut (V.power V.omega) (V.env V.omega)
    (fun s => ∃ n, V.mem n (s 1) ∧ V.sub (s 0) n) (by int16410)
  change ∀ U, V.mem U K ↔ V.mem U (V.power V.omega) ∧
    ∃ n, V.mem n V.omega ∧ V.sub U n at k
  have low (i) (t : V.mem i V.empty) : V.mem i V.omega := (V.laws.empty_spec _ t).elim
  have init := (k V.empty).mpr ⟨(V.laws.power_spec _ _).mpr low,
    _,V.laws.infinity.1.1,fun _ e => e⟩
  have step (U x) (u : V.mem U K) (t : V.mem x V.omega) : V.mem (V.adjoin U x) K := by
    obtain ⟨b,n,hn,d⟩ := (k _).mp u
    refine (k _).mpr ⟨(V.laws.power_spec _ _).mpr (fun i e => ((V.adjoin_iff _ _ _).mp e).elim
      ((V.laws.power_spec _ _).mp b i) (fun l => l.symm ▸ t)),?_⟩
    have bound (e : V.sub n x) : ∃ m, V.mem m V.omega ∧ V.sub (V.adjoin U x) m := by
      refine ⟨_,V.laws.infinity.1.2 _ t,?_⟩
      intro i l
      exact (V.mem_succ _ _).mpr (((V.adjoin_iff _ _ _).mp l).imp_left (fun v => e i (d i v)))
    rcases V.omega_ord.2.2 _ _ hn t with e|e|e
    · exact bound (fun _ v => e ▸ v)
    · exact bound (V.omega_ord.2.1 _ t _ e)
    · exact ⟨n,hn,fun i l => ((V.adjoin_iff _ _ _).mp l).elim (d i) (fun b => b.symm ▸ e)⟩
  exact ((k _).mp (closed_finite init step a h)).2

end IU13B2.Dyadic
