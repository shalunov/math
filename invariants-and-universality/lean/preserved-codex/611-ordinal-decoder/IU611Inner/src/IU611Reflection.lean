import IU611Bounds

/-! Reflection for each external membership formula, including arbitrary
finite parameter lists from a common stage. The chain is an actual set
function on the model's ω. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u}
variable [z : ZF M] {a b c d e f g i j x y t : M.obj}
variable {E : Context M α} {p q v w h k s : M.obj}

variable {l δ : M.obj} {φ : Formula}

def Closed (M : Sets.{u}) [ZF M] (a δ t : M.obj) (φ : Formula) :=
  Level M a δ t ∧ δ ≠ M.empty ∧
  ∀ i, M.mem i δ → ∃ j b, M.mem j δ ∧ M.mem i j ∧ Level M a j b ∧ Bounds M a b t φ

theorem stepRun (a : M.obj) (hl : M.Ordinal l) (φ : Formula)
    (hf : (climb a hl φ).Run M.omega f) (hi : M.mem i M.omega) :
    ∃ j b v, M.sub l j ∧ (∀ n, M.mem n i → M.Ordinal (M.app f n) → M.sub (M.app f n) j) ∧
      Level M a j b ∧ Level M a (M.app f i) v ∧ M.mem j (M.app f i) ∧ Bounds M a b v φ := by
  obtain ⟨g,hg,h⟩ := (climb a hl φ).past (omegaOrdinal M) hf hi
  change Next M a l φ g (M.app f i) at h
  obtain ⟨j,b,v,hr,hb,hv,lt,k⟩ := h.2.1
  refine ⟨_,_,_,fun x hx => (hr x).mpr (.inl hx),?_,hb,hv,lt,k⟩
  obtain ⟨g',_,hg',sub,_,_⟩ := hf.2 i hi
  have eq := (climb a hl φ).compatible (memberOrd (omegaOrdinal M) hi) hg
    ((climb a hl φ).runRestrict hf ((omegaTrans M) _ hi) (memberOrd (omegaOrdinal M) hi) hg' sub)
  subst g'
  intro n hn ho x hx
  have he := hg.1.2 n hn
  rw [restricted hf.1 hg.1 sub hn] at he
  exact (hr x).mpr (.inr ⟨_,_,he,ho,hx⟩)

theorem closedExists (a : M.obj) (hl : M.Ordinal l) (φ : Formula) :
    ∃ δ t, M.mem l δ ∧ Closed M a δ t φ := by
  obtain ⟨f,hf⟩ := (climb a hl φ).existsRun (omegaOrdinal M)
  obtain ⟨δ,ho,hr⟩ := roofExists hl f
  obtain ⟨t,ht⟩ := levelExists a ho
  have ord (i) (hi : M.mem i M.omega) : M.Ordinal (M.app f i) := by
    obtain ⟨_,_,_,_,_,_,hv,_⟩ := stepRun a hl φ hf hi
    exact hv.1
  have sub (i) (hi : M.mem i M.omega) : M.sub (M.app f i) δ :=
    fun _ k => (hr _).mpr (.inr ⟨_,_,hf.1.2 _ hi,ord _ hi,k⟩)
  have large {i j} (hi : M.Ordinal i) (hj : M.Ordinal j) (hij : M.sub i j)
      {v} (hv : M.Ordinal v) (lt : M.mem j v) : M.mem i v := by
    rcases ordinalSub hi.1 hj hij with rfl|k
    · exact lt
    exact hv.1 _ lt _ k
  have lo : M.mem l (M.app f M.empty) := by
    obtain ⟨_,_,_,h,_,hb,hv,lt,_⟩ := stepRun a hl φ hf z.infinity.1.1
    exact large hl hb.1 h hv.1 lt
  have hδ := sub _ z.infinity.1.1 _ lo
  refine ⟨_,_,hδ,ht,fun e => z.empty_spec _ (e ▸ hδ),fun i hi => ?_⟩
  have ex : ∃ n, M.mem n M.omega ∧ M.mem i (M.app f n) := by
    rcases (hr _).mp hi with k|⟨n,y,hy,_,k⟩
    · exact ⟨_,z.infinity.1.1,(ord _ z.infinity.1.1).1 _ lo _ k⟩
    obtain ⟨hn,rfl⟩ := val hf.1 hy
    exact ⟨_,hn,k⟩
  obtain ⟨n,hn,k⟩ := ex
  have hs := z.infinity.1.2 _ hn
  obtain ⟨j,b,v,_,prev,hb,hv,lt,bnd⟩ := stepRun a hl φ hf hs
  exact ⟨_,_,sub _ hs _ lt,prev n (succMem.mpr (.inr rfl)) (ord _ hn) _ k,hb,
    boundsMono (hv.mono ht (sub _ hs)) bnd⟩

theorem Closed.lim (h : Closed M a δ t φ) (hi : M.mem i δ) : M.mem (M.succ i) δ := by
  obtain ⟨j,b,hj,lt,hb,_⟩ := h.2.2 _ hi
  have sub : M.sub (M.succ i) j := by
    intro x hx
    rcases succMem.mp hx with k|rfl
    · exact hb.1.1 _ lt _ k
    exact lt
  rcases ordinalSub (succOrdinal (memberOrd h.1.1 hi)).1 hb.1 sub with e|k
  · exact e.symm ▸ hj
  exact h.1.1.1 _ hj _ k

theorem Closed.finite (h : Closed M a δ t φ) {r : Nat → M.obj} (hr : ∀ i, M.mem (r i) t)
    (n : Nat) : ∃ j b, M.mem j δ ∧ Level M a j b ∧ ∀ i, i < n → M.mem (r i) b := by
  induction n with
  | zero =>
    obtain ⟨j,hj,_⟩ := z.foundation _ h.2.1
    obtain ⟨_,hb⟩ := levelExists a (memberOrd h.1.1 hj)
    exact ⟨_,_,hj,hb,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    obtain ⟨j,b,hj,hb,k⟩ := ih
    obtain ⟨l,c,hl,hc,p⟩ := (h.1.limit h.2.1 (fun _ => h.lim) _).mp (hr n)
    rcases compareSub hb.1 hc.1 with e|e
    · refine ⟨_,_,hl,hc,fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · exact hb.mono hc e _ (k _ lt)
      exact p
    refine ⟨_,_,hj,hb,fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · exact k _ lt
    exact hc.mono hb e _ p

theorem Closed.reflect (h : Closed M a δ t φ) {r : Nat → M.obj} (hr : ∀ i, M.mem (r i) t) :
    InL M a φ r ↔ Holds M (fun x => M.mem x t) r φ := by
  induction φ generalizing r with
  | eq | mem | bot => rfl
  | imp φ ψ ih jh =>
    have cl : Closed M a δ t φ := by
      refine ⟨h.1,h.2.1,fun i hi => ?_⟩
      obtain ⟨j,b,hj,lt,hb,k⟩ := h.2.2 i hi
      exact ⟨_,_,hj,lt,hb,k.1⟩
    have cr : Closed M a δ t ψ := by
      refine ⟨h.1,h.2.1,fun i hi => ?_⟩
      obtain ⟨j,b,hj,lt,hb,k⟩ := h.2.2 i hi
      exact ⟨_,_,hj,lt,hb,k.2⟩
    exact imp_congr (ih cl hr) (jh cr hr)
  | all φ ih =>
    have cl : Closed M a δ t φ := by
      refine ⟨h.1,h.2.1,fun i hi => ?_⟩
      obtain ⟨j,b,hj,lt,hb,k⟩ := h.2.2 i hi
      exact ⟨_,_,hj,lt,hb,k.2⟩
    have ext (y) (hy : M.mem y t) (i) : M.mem (push y r i) t := by
      cases i with
      | zero => exact hy
      | succ i => exact hr _
    constructor
    · intro k y hy
      exact (ih cl (ext y hy)).mp (k y ⟨_,_,h.1,hy⟩)
    intro k
    apply Classical.byContradiction
    intro bad
    obtain ⟨j,b,hj,hb,m⟩ := h.finite hr (width (.all φ))
    obtain ⟨l,c,_,lt,hc,p⟩ := h.2.2 j hj
    obtain ⟨y,hy,e⟩ := probeApply p.1 (Nat.le_refl _) (fun i hi =>
      hb.mono hc (hc.1.1 _ lt) _ (m i hi)) bad
    exact e ((ih cl (ext y hy)).mpr (k y hy))

end IU611.L
