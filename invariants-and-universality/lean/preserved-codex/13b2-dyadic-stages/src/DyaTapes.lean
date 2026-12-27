import IUBankIteration
/-! Real codes are subsets of the model's omega, including its nonstandard digits. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
namespace IU13B2.Dyadic
variable {V : ZFCModel.{0}}


def Count (V : ZFCModel.{0}) (a : V.obj) := V.AtMost a V.omega
def C (V : ZFCModel.{0}) := V.power V.omega
def Tail (V : ZFCModel.{0}) (o x n : V.obj) :=
  ∀ i, V.mem i o → ¬V.mem i n → (V.mem i x ↔ V.mem n x)
def Eventual (V : ZFCModel.{0}) (o x : V.obj) :=
  ∃ n, V.mem n o ∧ Tail V o x n

theorem omegaInf (V : ZFCModel.{0}) : V.InfiniteCard V.omega := ⟨V.omega_card,.inl rfl⟩

theorem zero_real (V : ZFCModel.{0}) : V.mem V.empty (C V) :=
  (V.laws.power_spec _ _).mpr fun _ h => (V.laws.empty_spec _ h).elim

theorem split_count {A i : V.obj}
    (uniq : ∀ x y, V.mem x A → V.mem y A → (V.mem i x ↔ V.mem i y) → x = y) :
    Count V A := by
  obtain ⟨r,h⟩ := V.relate A V.omega (push i (V.env V.empty))
    (fun s => V.mem (s 2) (s 0) ↔ s 1 = s 3) (by int16410)
  change V.Rel A V.omega r (fun x n => V.mem i x ↔ n = V.empty) at h
  apply disjoint_codes h
  · intro x _
    by_cases b : V.mem i x
    · exact ⟨_,V.laws.infinity.1.1,fun _ => rfl,fun _ => b⟩
    · exact ⟨_,V.laws.infinity.1.2 _ V.laws.infinity.1.1,
        fun t => (b t).elim,fun e => (V.succ_ne _ e).elim⟩
  · exact fun x y _ hx hy _ p q => uniq x y hx hy (p.trans q.symm)

theorem trace (V : ZFCModel.{0}) (x n : V.obj) :
    ∃ y, V.mem y (V.power n) ∧ ∀ k, V.mem k y ↔ V.mem k n ∧ V.mem k x := by
  obtain ⟨y,h⟩ := V.cut n (V.env x) (fun s => V.mem (s 0) (s 1)) (by int16410)
  exact ⟨y,(V.laws.power_spec _ _).mpr (fun k hk => ((h k).mp hk).1),h⟩

theorem succ_count {n : V.obj} (hc : Count V (V.power n)) :
    Count V (V.power (V.succ n)) := by
  obtain ⟨r,hr⟩ := V.relate (V.power n) (V.power (V.succ n)) (V.env n)
    (fun s => ∀ i, V.mem i (s 0) ↔ V.mem i (s 2) ∧ V.mem i (s 1)) (by int16410)
  change V.Rel (V.power n) (V.power (V.succ n)) r
    (fun y x => ∀ i, V.mem i y ↔ V.mem i n ∧ V.mem i x) at hr
  apply cover_bound (r := r) (omegaInf V) hc
  · intro x hx
    obtain ⟨y,hy,e⟩ := trace V x n
    exact ⟨y,hy,(hr.2 _ _ hy hx).mpr e⟩
  · intro y hy A hA
    apply split_count (i := n)
    intro x z hx hz eq
    obtain ⟨u,e⟩ := (hA _).mp hx
    obtain ⟨v,t⟩ := (hA _).mp hz
    have f := (hr.2 _ _ hy u).mp e
    have g := (hr.2 _ _ hy v).mp t
    apply V.laws.ext
    intro i
    constructor
    · intro h
      rcases (V.mem_succ _ _).mp ((V.laws.power_spec _ _).mp u i h) with b|b
      · exact ((g _).mp ((f _).mpr ⟨b,h⟩)).2
      · subst i; exact eq.mp h
    · intro h
      rcases (V.mem_succ _ _).mp ((V.laws.power_spec _ _).mp v i h) with b|b
      · exact ((f _).mp ((g _).mpr ⟨b,h⟩)).2
      · subst i; exact eq.mpr h

theorem digits_count (V : ZFCModel.{0}) (n : V.obj) (hn : V.mem n V.omega) :
    Count V (V.power n) := by
  let c (n : V.obj) := ∃ S, (∀ z, V.mem z S ↔ V.sub z n) ∧ V.AtMost S V.omega
  have eq (x) : c x ↔ Count V (V.power x) := by
    constructor
    · rintro ⟨S,h,t⟩
      have p : S = V.power x := V.laws.ext _ _ fun z => (h z).trans (V.laws.power_spec _ _).symm
      exact p ▸ t
    · exact fun h => ⟨_,V.laws.power_spec x,h⟩
  apply (eq _).mp
  refine V.induct (V.env V.omega)
    (fun s => ∃ S, (∀ z, V.mem z S ↔ V.sub z (s 0)) ∧ V.AtMost S (s 1))
    (by sets16410) ?_ ?_ n hn
  · apply (eq _).mpr
    apply split_count (i := V.empty)
    intro x y hx hy _
    exact V.laws.ext _ _ fun i =>
      ⟨fun e => (V.laws.empty_spec i ((V.laws.power_spec _ _).mp hx i e)).elim,
       fun e => (V.laws.empty_spec i ((V.laws.power_spec _ _).mp hy i e)).elim⟩
  · exact fun x _ h => (eq _).mpr (succ_count ((eq x).mp h))

theorem tail_count {A n : V.obj} (hn : V.mem n V.omega)
    (hA : V.sub A (C V)) (tail : ∀ x, V.mem x A → Tail V V.omega x n) :
    Count V A := by
  obtain ⟨r,hr⟩ := V.relate A (V.power (V.succ n)) (V.env (V.succ n))
    (fun s => ∀ i, V.mem i (s 1) ↔ V.mem i (s 2) ∧ V.mem i (s 0)) (by int16410)
  change V.Rel A (V.power (V.succ n)) r
    (fun x y => ∀ i, V.mem i y ↔ V.mem i (V.succ n) ∧ V.mem i x) at hr
  refine trans (disjoint_codes hr (fun x _ => trace V x _) ?_)
    (digits_count V _ (V.laws.infinity.1.2 _ hn))
  intro x z y hx hz _ p q
  have same (k) (h : V.mem k (V.succ n)) : V.mem k x ↔ V.mem k z :=
    ⟨fun e => ((q _).mp ((p _).mpr ⟨h,e⟩)).2,fun e => ((p _).mp ((q _).mpr ⟨h,e⟩)).2⟩
  apply V.laws.ext
  intro k
  by_cases b : V.mem k n
  · exact same _ ((V.mem_succ _ _).mpr (.inl b))
  by_cases t : V.mem k V.omega
  · exact (tail _ hx k t b).trans
      ((same n ((V.mem_succ _ _).mpr (.inr rfl))).trans (tail _ hz k t b).symm)
  · exact ⟨fun h => (t ((V.laws.power_spec _ _).mp (hA _ hx) _ h)).elim,
      fun h => (t ((V.laws.power_spec _ _).mp (hA _ hz) _ h)).elim⟩

theorem dyadic_set (V : ZFCModel.{0}) :
    ∃ E, Count V E ∧ ∀ x, V.mem x E ↔ V.mem x (C V) ∧ Eventual V V.omega x := by
  obtain ⟨E,hE⟩ := V.cut (C V) (V.env V.omega)
    (fun s => Eventual V (s 1) (s 0)) (by unfold Eventual Tail; int16410)
  change ∀ x, V.mem x E ↔ V.mem x (C V) ∧ Eventual V V.omega x at hE
  obtain ⟨r,hr⟩ := V.relate V.omega E (V.env V.omega)
    (fun s => Tail V (s 2) (s 1) (s 0)) (by unfold Tail; int16410)
  change V.Rel V.omega E r (fun n x => Tail V V.omega x n) at hr
  refine ⟨E,cover_bound (r := r) (omegaInf V) (V.refl_bound _) ?_ ?_,hE⟩
  · intro x hx
    obtain ⟨n,hn,e⟩ := ((hE _).mp hx).2
    exact ⟨n,hn,(hr.2 _ _ hn hx).mpr e⟩
  · intro n hn U hU
    refine tail_count hn (fun _ h => ((hE _).mp ((hU _).mp h).1).1) ?_
    intro x hx
    obtain ⟨e,t⟩ := (hU _).mp hx
    exact (hr.2 _ _ hn e).mp t

end IU13B2.Dyadic
