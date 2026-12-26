import IU1083Absorb

/-! Replacement for ω-indexed graphs and matrices. The hypotheses on
the relation are proved separately for each application, before a model
is given. -/
noncomputable section
namespace IU1083.FO.Streams
open IU1082 IUActualGroundForcing ZFSet Represented Numbers
variable {M : Z} {n : ℕ} {s : ℕ → Z}

theorem graph_value (b : Basic M) (h : graph s ∈ M) (i : ℕ) : s i ∈ M :=
  (components b.trans h ((mem_graph s i _).mpr rfl)).2

theorem omega_elim {z : Z} (h : z ∈ ZFSet.omega) : ∃ i, nat i = z := by
  rw [omega_eq_nat_range] at h
  exact mem_range.mp h

def Defines (M : Z) (s : ℕ → Z) (p : Z → Z → Prop) :=
  ∀ i, s i ∈ M ∧ ∀ v ∈ M, p (nat i) v ↔ s i = v

def Line (M : Z) (p : Z → Z → Prop) (f : Z) :=
  ∀ z ∈ M, z ∈ f ↔ ∃ i ∈ M, Number i ∧ ∃ v ∈ M, p i v ∧ z = pair i v

theorem line_iff (b : Basic M) {p} (hs : graph s ∈ M) (h : Defines M s p) {f} (hf : f ∈ M) :
    Line M p f ↔ graph s = f := by
  have k (z : Z) : z ∈ graph s ↔ ∃ i ∈ M, Number i ∧ ∃ v ∈ M, p i v ∧ z = pair i v := by
    rw [graph,mem_range]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,natural b i,⟨i,rfl⟩,_,(h i).1,((h i).2 _ (h i).1).mpr rfl,rfl⟩
    · rintro ⟨_,_,⟨i,rfl⟩,v,hv,t,rfl⟩
      exact ⟨i,congrArg _ (((h i).2 _ hv).mp t)⟩
  constructor
  · intro u
    exact ZFSet.ext fun z => ⟨fun hz => (u z (b.trans.mem_trans hz hs)).mpr ((k z).mp hz),
      fun hz => (k z).mpr ((u z (b.trans.mem_trans hz hf)).mp hz)⟩
  · rintro rfl z _
    exact k z

theorem make {p : Z → Env (n+2) → Prop} (h : Represented p) :
    ∀ᶠ M in finiteZFC, ∀ (e : Env n), In M e → ∀ s : ℕ → Z,
      Defines M s (fun i v => p M (Fin.cons v (Fin.cons i e))) → graph s ∈ M := by
  have h' : Represented (fun M (a : Env (n+2)) => ∃ v ∈ M,
      p M (Fin.cons v (Fin.tail a)) ∧ a 0 = pair (a (Fin.succ 0)) v) := by
    apply Represented.some
    apply both
    · apply sub h
      intro i
      cases i using Fin.cases with
      | zero => exact ⟨0,fun _ => rfl⟩
      | succ i => exact ⟨i.succ.succ,fun _ => rfl⟩
    · apply pairEq
  filter_upwards [basic,h'.image] with M b k e he s hs
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.tail_cons] at k
  obtain ⟨Y,hy,r⟩ := k e he _ b.infinity (by
    intro z hz
    obtain ⟨i,rfl⟩ := omega_elim hz
    refine ⟨_,b.pair (natural b i) (hs i).1,
      ⟨_,(hs i).1,((hs i).2 _ (hs i).1).mpr rfl,rfl⟩,?_⟩
    rintro _ _ ⟨v,hv,t,rfl⟩
    exact congrArg (pair (nat i)) (((hs i).2 v hv).mp t).symm)
  suffices Y = graph s by rwa [← this]
  apply ZFSet.ext
  intro z
  rw [graph,mem_range]
  constructor
  · intro hz
    obtain ⟨x,hx,v,hv,t,rfl⟩ := (r z (b.trans.mem_trans hz hy)).mp hz
    obtain ⟨i,rfl⟩ := omega_elim hx
    exact ⟨i,congrArg _ (((hs i).2 v hv).mp t)⟩
  · rintro ⟨i,rfl⟩
    exact (r _ (b.pair (natural b i) (hs i).1)).mpr
      ⟨_,nat_omega i,_,(hs i).1,((hs i).2 _ (hs i).1).mpr rfl,rfl⟩

theorem matrix_of {p : Z → Env (n+3) → Prop} (h : Represented p) :
    ∀ᶠ M in finiteZFC, ∀ (e : Env n), In M e → ∀ s : ℕ → ℕ → Z,
      (∀ i, Defines M (s i) (fun j v => p M (Fin.cons v (Fin.cons j (Fin.cons (nat i) e))))) →
      graph (fun i => graph (s i)) ∈ M := by
  have t : Represented (fun M (a : Env (n+2)) =>
      Line M (fun j v => p M (Fin.cons v (Fin.cons j (Fin.tail a)))) (a 0)) := by
    unfold Line
    apply every
    apply equiv
    · apply member
    apply Represented.some
    apply both
    · apply number_def
    apply Represented.some
    apply both
    · apply sub h
      intro i
      cases i using Fin.cases with
      | zero => exact ⟨0,fun _ => rfl⟩
      | succ i =>
        cases i using Fin.cases with
        | zero => exact ⟨Fin.succ 0,fun _ => rfl⟩
        | succ i => exact ⟨i.succ.succ.succ.succ,fun _ => rfl⟩
    · apply pairEq
  filter_upwards [basic,make h,make t] with M b u v e he s hs
  have k (i : ℕ) := u _ (he.push (natural b i)) _ (hs i)
  exact v e he _ fun i => ⟨k i,fun _ hf => line_iff b (k i) (hs i) hf⟩

theorem image : ∀ᶠ M in finiteZFC, ∀ s, graph s ∈ M → ZFSet.range s ∈ M := by
  have h : Represented (fun _ (e : Env 3) => ∃ i ∈ e 1, pair i (e 0) ∈ e 2) := by
    apply existsIn
    apply pairMem
  filter_upwards [basic,ground,h.sep] with M b g k s hs
  convert k _ ((nilIn.push hs).push b.infinity) _ (child_mem hs g) using 1
  apply ZFSet.ext
  intro z
  rw [mem_range,mem_sep]
  constructor
  · rintro ⟨i,rfl⟩
    have e := (mem_graph s i _).mpr rfl
    exact ⟨right_bound e,_,nat_omega i,e⟩
  · rintro ⟨_,j,hj,u⟩
    obtain ⟨i,rfl⟩ := omega_elim hj
    exact ⟨i,(mem_graph s i _).mp u⟩

theorem step : ∀ᶠ M in finiteZFC, ∀ a ∈ M, ∀ b ∈ M,
    graph (fun i => if i = 0 then a else b) ∈ M := by
  have h : Represented (fun _ (e : Env 4) =>
      (e 1 = nat 0 ∧ e 2 = e 0) ∨ (e 1 ≠ nat 0 ∧ e 3 = e 0)) :=
    ((zero_def 1).both (equal 2 0)).either ((zero_def 1).no.both (equal 3 0))
  filter_upwards [make h] with M k a ha b hb
  apply k _ ((nilIn.push hb).push ha)
  intro i
  change (if i = 0 then a else b) ∈ M ∧ ∀ v ∈ M,
    (nat i = nat 0 ∧ a = v ∨ nat i ≠ nat 0 ∧ b = v) ↔ (if i = 0 then a else b) = v
  by_cases hi : i = 0 <;> simp [nat_injective.eq_iff,hi,ha,hb]

theorem tag_graph : ∀ᶠ M in finiteZFC, ∀ a ∈ M, ∀ s, graph s ∈ M →
    graph (fun i => pair a (s i)) ∈ M := by
  have h : Represented (fun M (e : Env 4) => ∃ v ∈ M, pair (e 1) v ∈ e 2 ∧
      e 0 = pair (e 3) v) := by
    apply Represented.some
    apply both
    · apply pairMem
    · apply pairEq
  filter_upwards [basic,make h] with M b k a ha s hs
  apply k _ ((nilIn.push ha).push hs)
  intro i
  have hm := graph_value b hs i
  refine ⟨b.pair ha hm,fun v _ => ?_⟩
  change (∃ z ∈ M, pair (nat i) z ∈ graph s ∧ v = pair a z) ↔ pair a (s i) = v
  simp [mem_graph,hm,eq_comm]

end IU1083.FO.Streams
