import FirstJump.Minima.Internal.Rank
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
open Classical Computes RR.Internal
set_option maxHeartbeats 3400000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {o a b c d f : Fn M}
variable {x y z r m U V W : Real M} {i j k n t s w : N M}

open RR.Internal.Cubical

/-- Every finite prefix of the least path appears permanently among the
least clopen survivors. This uses compactness *inside* the model. -/
theorem Approx.stable (p : Approx y m U f) (i : N M) :
    ∃ b, i ≤ b ∧ ∀ s, b ≤ s → Agree m (sample (f s)) i := by
  let P := fun n r => i ≤ n ∧ (rank r i < rank m i → stage U 0 n r)
  have d : ChoiceDef M P := fun n r => ((Num.const _).le n).and
    (((rankD r (Num.const _)).lt (Num.const _)).imp
      (stageD (RV.const _) (Num.const _) n r))
  have l (n) : Local n (P n) := by
    intro a b e h
    refine ⟨h.1,fun u => stageL _ _ _ _ _ e (h.2 ?_)⟩
    rwa [rank_agree (e.mono h.1)]
  have u (s n) (v : s ≤ n) (r) (q : P s r) : P n r :=
    ⟨ll q.1 v,fun e => stage_mono v _ (q.2 e)⟩
  have c (r) : ∃ n, P n r := by
    by_cases h : OpenAt U 0 r
    · obtain ⟨s,e⟩ := (covered _ _ _).mp h
      exact ⟨plus i s,leP _ _,fun _ => stage_mono (leQ _ _) _ e⟩
    exact ⟨i,refl _,fun t => (nlt (lex_rank (p.least r h) i) t).elim⟩
  obtain ⟨b,q⟩ := bounded_stage d l u c
  refine ⟨b,(q m).1,fun s h => rank_eq_agree (anti ?_ ?_)⟩
  · apply (total _ _).resolve_right
    exact fun z => (p.best s).1 (stage_mono h _ ((q _).2 z))
  exact rank_before (ll (q m).1 h) ((p.best s).le (fun z => p.inside (stage_open _ z)))

theorem Approx.persistence (p : Approx y m U f) (h : i ≤ s)
    (a : Agree m (sample (f s)) i) (l : s ≤ t) : Agree m (sample (f t)) i := by
  apply rank_eq_agree
  apply anti
  · rw [rank_agree a]
    exact rank_before h ((p.best s).le (fun z => (p.best t).1 (stage_mono l _ z)))
  exact rank_before (ll h l) ((p.best t).le (fun z => p.inside (stage_open _ z)))

/-- Equality of two internal suprema given by cofinal nondecreasing dyadics.
The comparison of a_s/2^s with d_i/2^i is by cross multiplication in M. -/
def SameSup (a d : Fn M) :=
  (∀ s, ∃ i, stretch (a s) i ≤ stretch (d i) s) ∧
  (∀ i, ∃ s, stretch (d i) s ≤ stretch (a s) i)

/-- Normalized increasing rational approximation to the binary scalar. -/
def LeftCE (y m : Real M) :=
  ∃ a : Fn M, Computes (bit y) a ∧ a 0 = 0 ∧
    (∀ s t, s ≤ t → stretch (a s) t ≤ stretch (a t) s) ∧
    SameSup a (rank m)

theorem RandomMinimum.leftCE (h : RandomMinimum y m) : LeftCE y m := by
  obtain ⟨U,f,p⟩ := h.approx
  let a := fun n => rank (sample (f n)) n
  refine ⟨a,rankPC p.program ident,rank_zero _,?_,?_,?_⟩
  · intro s t l
    have b := (p.best s).le (r:=sample (f t)) (fun z => (p.best t).1 (stage_mono l _ z))
    exact ll (stretch_mono _ b) (rank_mono _ l)
  · intro s
    exact ⟨s,stretch_mono _ ((p.best s).le (fun z => p.inside (stage_open _ z)))⟩
  intro i
  obtain ⟨b,e,t⟩ := p.stable i
  refine ⟨b,?_⟩
  rw [rank_agree (t _ (refl _))]
  exact rank_mono _ e

theorem LeftCE.rationals (h : LeftCE y m) :
    ∃ a b : Fn M, Computes (bit y) a ∧ Computes (bit y) b ∧ a 0 = 0 ∧
      (∀ i, b i = pow i ∧ 0 < b i) ∧
      (∀ s t, s ≤ t → stretch (a s) t ≤ stretch (a t) s) ∧ SameSup a (rank m) := by
  obtain ⟨a,u,z,v,d⟩ := h
  exact ⟨a,pow,u,shiftPC (kon 1) ident,z,fun i => ⟨rfl,pow_pos i⟩,v,d⟩

/-- Equality of all strict dyadic lower cuts, including dyadic endpoints. -/
theorem SameSup.cut_iff (h : SameSup a d) (i k : N M) :
    (∃ s, stretch k s < stretch (a s) i) ↔ (∃ t, stretch k t < stretch (d t) i) := by
  have e {a d : Fn M} (u : ∀ s, ∃ t, stretch (a s) t ≤ stretch (d t) s)
      (v : ∃ s, stretch k s < stretch (a s) i) : ∃ t, stretch k t < stretch (d t) i := by
    obtain ⟨s,l⟩ := v
    obtain ⟨t,r⟩ := u s
    have b := stretch_lt t l
    rw [stretch_swap _ s t,stretch_swap _ i t] at b
    have g := tll b (stretch_mono i r)
    rw [stretch_swap (d t) s i] at g
    exact ⟨t,(split_lt _ _).resolve_right fun q => nlt (stretch_mono s q) g⟩
  exact ⟨e h.1,e h.2⟩

/-- Arbitrary internal rational names for a nonnegative scalar, with
equality certified by the strict dyadic lower cut. -/
def RationalName (m : Real M) (a b : Fn M) :=
  (∀ i, 0 < b i) ∧
  (∀ s t, s ≤ t → Rounding.times (b t) (a s) ≤ Rounding.times (b s) (a t)) ∧
  ∀ i k, (∃ s, Rounding.times (b s) k < stretch (a s) i) ↔
    (∃ t, stretch k t < stretch (rank m t) i)

def RationalLeftCE (y m : Real M) :=
  ∃ a b, Computes (bit y) a ∧ Computes (bit y) b ∧ RationalName m a b

theorem LeftCE.name (h : LeftCE y m) :
    ∃ a b, Computes (bit y) a ∧ Computes (bit y) b ∧ a 0 = 0 ∧ RationalName m a b := by
  obtain ⟨a,u,z,v,d⟩ := h
  refine ⟨a,pow,u,shiftPC (kon 1) ident,z,pow_pos,?_,?_⟩
  · intro s t l
    rw [Rounding.times_pow,Rounding.times_pow]
    exact v _ _ l
  intro i k
  simp only [Rounding.times_pow]
  exact d.cut_iff i k

theorem LeftCE.rational (h : LeftCE y m) : RationalLeftCE y m := by
  obtain ⟨a,b,u,v,_,t⟩ := h.name
  exact ⟨a,b,u,v,t⟩

theorem RandomMinimum.rational (h : RandomMinimum y m) : RationalLeftCE y m :=
  h.leftCE.rational

end FirstJump.Minima.Internal
