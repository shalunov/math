import IU885BitPrice

/-! A finite clopen split in any prescribed suffix. Adding one word at
a time, stop at the first crossing of half mass. The amount of overshoot
is bounded by the uniform cylinder bound, even for nonstandard stages. -/
namespace InvariantsUniversality.Internal884.Q885
open ZF InvariantsUniversality.Internal884.Bind Transfer
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {Q W p ρ m n x y A B U v t D E r : M}

def Span (m n D A : M) := ∀ x, x ∈ₘ A ↔ Tape x ∧
  ∃ r, r ∈ₘ D ∧ ∀ i, i ∈ₘ n → ¬i ∈ₘ m → (i ∈ₘ r ↔ i ∈ₘ x)

theorem make_span (m n D : M) : ∃ A, Span m n D A := by
  obtain ⟨A,k⟩ := separation (power ωₘ) (fun x => ∃ r, r ∈ₘ D ∧
    ∀ i, i ∈ₘ n → ¬i ∈ₘ m → (i ∈ₘ r ↔ i ∈ₘ x)) (by iu884_formula)
  exact ⟨A,fun i => (k _).trans (and_congr power_spec Iff.rfl)⟩

theorem Span.unique (a : Span m n D A) (b : Span m n D B) : A = B :=
  ZF.ext fun x => (a x).trans (b x).symm

theorem Span.is_open (a : Span m n D A) (k : n ∈ₘ ωₘ) : OpenBits ωₘ A := by
  refine ⟨fun _ t => power_spec.mpr ((a _).mp t).1,fun x t => ?_⟩
  obtain ⟨_,w,j,b⟩ := (a x).mp t
  refine ⟨n,cap x n,nat_sub _ k,Column.ordinal_finite k,mem_cap _ _,fun y hy l =>
    (a y).mpr ⟨hy,w,j,fun i e h => (b i e h).trans ?_⟩⟩
  exact (and_iff_left e).symm.trans (((mem_cap _ _ i).symm.trans (l i)).trans (and_iff_left e))

theorem Span.add (a : Span m n D A) (u : Span m n E U)
    (b : BlockAt m n r B) (k : Adds D r E) : IU845.Union A B U := by
  intro x
  change x ∈ₘ U ↔ x ∈ₘ A ∨ x ∈ₘ B
  rw [a,b,u]
  constructor
  · rintro ⟨l,w,j,h⟩
    rcases (k w).mp j with d|rfl
    · exact .inl ⟨l,w,d,h⟩
    · exact .inr ⟨l,h⟩
  · rintro (⟨l,w,j,h⟩|⟨l,h⟩)
    · exact ⟨l,w,(k _).mpr (.inl j),h⟩
    · exact ⟨l,r,(k _).mpr (.inr rfl),h⟩

theorem span_all (m n : M) : Span m n (power n) (power ωₘ) := by
  intro x
  exact ⟨fun h => ⟨power_spec.mp h,cap x n,
    power_spec.mpr (fun _ j => ((mem_cap _ _ _).mp j).2),
    fun i t _ => (mem_cap _ _ i).trans (and_iff_left t)⟩,fun h => power_spec.mpr h.1⟩

theorem RepresentativeLaw.cap_union (h : RepresentativeLaw Q p W ρ)
    (j : IU845.Union A B U) (a : edge ρ A x) (b : edge ρ B y) (v : edge ρ U t)
    (r s : Price M) (l : ¬code r ∈ₘ x) (k : ¬code s ∈ₘ y) :
    ¬code (r+s) ∈ₘ t := by
  have Z := IU851.Join.host (model M)
  have w := IU851.Join.sameOmega (model M)
  have f := h.law
  obtain ⟨T,d⟩ := Z.hasDiff B A
  obtain ⟨z,u⟩ := f.1.get (IU845.Borel.diff w (f.1.pair b).1 (f.1.pair a).1 Z d)
  have le := f.mono Z w u b (fun _ t => ((d _).mp t).1)
  have e : IU845.Union A T U := by
    intro i
    rw [j,d]
    tauto
  have dis : IU845.Disjoint A T := fun i p q => ((d i).mp q).2 p
  exact price_sum_bound (f.2.2.1 _ _ _ _ _ _ dis e a u v) (f.1.pair a).2 (f.1.pair u).2
    l (fun p => k (le _ p)) le_rfl

def Crosses (ρ m n l t D : M) := ∃ E A v, Sub E D ∧ Span m n E A ∧
  edge ρ A v ∧ l ∈ₘ v ∧ ¬t ∈ₘ v

set_option maxHeartbeats 1700000 in
theorem RepresentativeLaw.crossing (h : RepresentativeLaw Q p W ρ)
    (k : n ∈ₘ ωₘ) (r s : Price M) (u : ∀ x, Tape x → ¬Heavy ρ (code s) m n x)
    (a : code r ∈ₘ IU851.Join.full (model M)) :
    Crosses ρ m n (code r) (code (r+s)) (power n) := by
  let P (D : M) := ∀ A v, Span m n D A → edge ρ A v → code r ∈ₘ v →
    Crosses ρ m n (code r) (code (r+s)) D
  have f : KFin (power n) := (k_nat n k).power
  suffices j : P (power n) from j _ _ (span_all m n) h.2.1 a
  refine kfin_ind f P (by iu884_formula) ?_ ?_
  · intro A v e q y
    have z : IU845.EmptySet A := by
      intro x hx
      obtain ⟨_,i,j,_⟩ := (e _).mp hx
      exact zero i j
    exact (h.law.2.1 _ _ z q _ y).elim
  intro D x E _ t j ih U v e q l
  obtain ⟨A,b⟩ := make_span m n D
  obtain ⟨y,d⟩ := h.law.1.get (open_borel (b.is_open k))
  by_cases p' : code r ∈ₘ y
  · obtain ⟨G,T,z,i,o,a',c',l'⟩ := ih A y b d p'
    exact ⟨G,T,z,fun w v' => (j _).mpr (.inl (i w v')),o,a',c',l'⟩
  obtain ⟨B,g⟩ := block_at m n x
  obtain ⟨z,c⟩ := h.law.1.get (g.borel k)
  have t' : Tape x := sub_trans (power_spec.mp t) (nat_sub _ k)
  have y' : ¬code s ∈ₘ z := fun a' => u _ t' ⟨B,z,g,c,a'⟩
  exact ⟨E,U,v,sub_self _,e,q,l,h.cap_union (b.add e g j) d c q r s p' y'⟩

theorem RepresentativeLaw.block_half (h : RepresentativeLaw Q p W ρ) (j : QuotientProjection Q p)
    (w : Nonprincipal Q W) (a : m ∈ₘ ωₘ) (s : Price M) (z : 0 < s) (l : s < 1) :
    ∃ n, n ∈ₘ ωₘ ∧ m ∈ₘ n ∧
      Crosses ρ m n (code (half M)) (code (half M+s)) (power n) := by
  obtain ⟨n,k,g,u⟩ := h.uniform_suffix j w a (price_positive z l)
  have o := IU851.Join.one845 (model M)
  exact ⟨n,k,g,h.crossing k (half M) s u ((o _).mpr (price_frac (half_lt M)))⟩
end InvariantsUniversality.Internal884.Q885
