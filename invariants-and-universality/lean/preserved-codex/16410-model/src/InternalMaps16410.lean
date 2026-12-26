import CohenEvaluation16410

/-! Express total maps directly in the pure membership language. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel
universe u
variable (M : ZFCModel.{u})

theorem D.graph (f a b : Nat) :
    M.D (fun s => M.Map (s f) (s a) (s b)) := by
  have h : M.D (fun s =>
      (∀ t, M.mem t (s f) → ∃ x y, M.mem x (s a) ∧ M.mem y (s b) ∧ t = M.ordered x y) ∧
      ∀ x, M.mem x (s a) → ∃ y, M.mem y (s b) ∧ M.atPair (s f) x y ∧
        ∀ z, M.mem z (s b) → M.atPair (s f) x z → z = y) := by int16410
  apply h.congr
  intro s
  constructor
  · intro g
    exact (Rel.map (P := M.atPair (s f)) ⟨g.1,fun _ _ _ _ => Iff.rfl⟩ g.2).1
  · intro g
    constructor
    · intro t ht
      obtain ⟨x,hx,e⟩ := g.1 t ht
      exact ⟨x,_,hx,(g.2 _ hx).1,e⟩
    · intro x hx
      exact ⟨_,(g.2 _ hx).1,(g.2 _ hx).2,fun _ _ hz => (map_at g hz).symm⟩

theorem D.injection (f a b : Nat) :
    M.D (fun s => M.Map (s f) (s a) (s b) ∧ M.InjOn (s f) (s a)) := by
  have h : M.D (fun s => M.Map (s f) (s a) (s b) ∧ ∀ x y z,
      M.atPair (s f) x z → M.atPair (s f) y z → x = y) := by
    apply D.both
    · apply D.graph
    · int16410
  apply h.congr
  intro s
  apply and_congr_right
  intro hf
  constructor
  · intro j x y hx hy e
    exact j _ _ _ (hf.2 _ hx).2 (e.symm ▸ (hf.2 _ hy).2)
  · intro i x y z hx hy
    exact i _ _ (pair_domain hf hx).1 (pair_domain hf hy).1
      ((map_at hf hx).trans (map_at hf hy).symm)

theorem D.atMost (a b : Nat) : M.D (fun s => M.AtMost (s a) (s b)) := by
  unfold Sets.AtMost
  apply D.some
  apply D.injection

theorem D.equi (a b : Nat) : M.D (fun s => M.Equinum (s a) (s b)) := by
  apply (D.both (D.atMost M a b) (D.atMost M b a)).congr
  intro s
  constructor
  · exact fun h => antisymm h.1 h.2
  · rintro ⟨f,hf,i,o⟩
    obtain ⟨g,hg,j,_,_⟩ := inverse hf i o
    exact ⟨⟨f,hf,i⟩,g,hg,j⟩

theorem mem_succ (x y : M.obj) : M.mem y (M.succ x) ↔ M.mem y x ∨ y = x := by
  rw [Sets.succ,M.laws.union_spec]
  constructor
  · rintro ⟨a,ha,h⟩
    rcases (M.laws.pair_spec _ _ _).mp ha with e|e <;> subst a
    · exact .inl h
    · exact .inr (((M.laws.pair_spec _ _ _).mp h).elim id id)
  · rintro (h|h)
    · exact ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),h⟩
    · exact ⟨_,(M.laws.pair_spec _ _ _).mpr (.inr rfl),(M.laws.pair_spec _ _ _).mpr (.inl h)⟩

theorem D.succEq (a b : Nat) : M.D (fun s => s a = M.succ (s b)) := by
  have h : M.D (fun s => ∀ x, M.mem x (s a) ↔ M.mem x (s b) ∨ x = s b) := by int16410
  apply h.congr
  intro s
  constructor
  · exact fun h => M.laws.ext _ _ fun x => (h x).trans (M.mem_succ _ _).symm
  · intro e x
    rw [e,M.mem_succ]

macro "sets16410" : tactic => `(tactic|
  repeat first | apply D.atom | apply D.equal | apply D.atPair | apply D.orderedEq
               | apply D.graph | apply D.injection | apply D.atMost | apply D.equi
               | apply D.succEq | apply D.sub | apply D.pairEq | apply D.both | apply D.either
               | apply D.iff | apply D.neg | apply D.imp | apply D.some | apply D.every)

theorem map_space (A B : M.obj) : ∃ F, ∀ f, M.mem f F ↔ M.Map f A B := by
  obtain ⟨C,hC⟩ := M.cartesian A B
  obtain ⟨F,hF⟩ := M.cut (M.power C) (push A (M.env B))
    (fun s => M.Map (s 0) (s 1) (s 2)) (by sets16410)
  refine ⟨F,fun f => ⟨fun hf => ((hF _).mp hf).2,fun hf => (hF _).mpr ⟨?_,hf⟩⟩⟩
  apply (M.laws.power_spec _ _).mpr
  intro z hz
  obtain ⟨x,hx,e⟩ := hf.1 _ hz
  exact (hC _).mpr ⟨x,_,hx,(hf.2 _ hx).1,e⟩

theorem induct (s : Nat → M.obj) (P : (Nat → M.obj) → Prop)
    (hd : M.D P) (zero : P (push M.empty s))
    (step : ∀ x, M.mem x M.omega → P (push x s) → P (push (M.succ x) s)) :
    ∀ x, M.mem x M.omega → P (push x s) := by
  obtain ⟨A,hA⟩ := M.cut M.omega s P hd
  have ha : M.inductiveSet A := by
    refine ⟨(hA _).mpr ⟨M.laws.infinity.1.1,zero⟩,?_⟩
    intro x hx
    obtain ⟨h,p⟩ := (hA _).mp hx
    exact (hA _).mpr ⟨M.laws.infinity.1.2 _ h,step x h p⟩
  exact fun x hx => ((hA x).mp (M.laws.infinity.2 A ha x hx)).2

theorem omega_ord : M.Ordinal M.omega := by
  have o := M.laws.omegaOne_spec.1.1
  have h := M.laws.omegaOne_spec.2.1
  have t := o.1 _ h
  exact ⟨o.2.1 _ h, fun x hx => o.2.1 _ (t x hx),
    fun x y hx hy => o.2.2 x y (t x hx) (t y hy)⟩

theorem succ_ne (x : M.obj) : M.succ x ≠ M.empty :=
  nonempty_set ((M.mem_succ x x).mpr (.inr rfl))

theorem succ_inj {x y : M.obj} (_hx : M.mem x M.omega) (hy : M.mem y M.omega)
    (e : M.succ x = M.succ y) : x = y := by
  have hx' := (M.mem_succ x x).mpr (.inr rfl)
  have hy' := (M.mem_succ y y).mpr (.inr rfl)
  rw [e] at hx'
  rw [← e] at hy'
  rcases (M.mem_succ _ _).mp hx' with h|h
  · rcases (M.mem_succ _ _).mp hy' with k|k
    · exact (not_self M y (M.omega_ord.2.1 _ hy _ h _ k)).elim
    · exact k.symm
  · exact h

theorem pred (x : M.obj) (hx : M.mem x M.omega) :
    x = M.empty ∨ ∃ y, M.mem y M.omega ∧ x = M.succ y :=
  M.induct (push M.empty (M.env M.omega))
    (fun s => s 0 = s 1 ∨ ∃ y, M.mem y (s 2) ∧ s 0 = M.succ y)
    (by sets16410) (.inl rfl) (fun y h _ => .inr ⟨y,h,rfl⟩) x hx

end IU16410.ZFCModel
