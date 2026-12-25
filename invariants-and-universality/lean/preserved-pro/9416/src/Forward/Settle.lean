import Forward.Lower
import Forward.Dense
import Mathlib.Data.Fintype.Pi

namespace InvariantsUniversality.SmoothFiber9416.JumpCode

variable {m : ℕ} {X : Type*}

/-- A finite view. The interior words are exposed, the frontier words are
seen through their columns, and ranks above the current cut are ignored. -/
structure View (m : ℕ) (X : Type*) where
  depth : ℕ
  rank : Fin m → ℕ
  raw : X → Fin m → PrefixName
  pay : X → Fin m → Tape

namespace View
variable (v : View m X)

def col (s : X) (i : Fin m) (k : ℕ) : Tape :=
  columnWord (v.raw s i k) (v.pay s i k)

def Same (s t : X) (N : ℕ) : Prop :=
  (∀ i, v.rank i < v.depth → ∀ k, k < N → v.raw s i k = v.raw t i k) ∧
  (∀ i, v.rank i = v.depth → ∀ k, k < N → ∀ a, a < N → v.col s i k a = v.col t i k a)

def Reads (w : Fin (m+1) → PrefixName) (s : X) (N : ℕ) : Prop :=
  ∀ i, v.rank i ≤ v.depth → ∀ k, k < N → v.raw s i k = w i.succ k

def SamePay (s t : X) (N : ℕ) : Prop :=
  ∀ i, v.rank i = v.depth → ∀ k, k < N → v.pay s i k = v.pay t i k

def Settles (D : X → ℕ → ℕ → Prop) (w : Fin (m+1) → PrefixName) : Prop :=
  ∃ N, ∀ s, v.Reads w s N → ∃ j, ¬ D s j (w 0 j).length ∧
    ∀ t, v.Reads w t N → v.SamePay s t N → ∀ a, D s j a ↔ D t j a

/-- The new columns are constrained by bit prefixes until all assignments
of the old payload bits have been considered. -/
structure Cell (m : ℕ) where
  len : ℕ
  word : Fin m → PrefixName
  mask : Fin m → ℕ → Tape
  target : PrefixName

variable (x : Fin (m+1) → PrefixName) (L : ℕ)

def Fits (p : Fin m → Fin L → Bool) (c : Cell m) (s : X) : Prop :=
  (∀ i, v.rank i < v.depth → ∀ k, k < c.len → v.raw s i k = c.word i k) ∧
  (∀ i, v.rank i = v.depth → ∀ k : Fin L,
    v.col s i k.val = columnWord (x i.succ k.val) (p i k)) ∧
  (∀ i, v.rank i = v.depth → ∀ k, L ≤ k → k < c.len →
    ∀ a, a < c.len → v.col s i k a = c.mask i k a)

def Good (D : X → ℕ → ℕ → Prop) (p : Fin m → Fin L → Bool) (c : Cell m) : Prop :=
  ∃ j, j < c.len ∧ ∃ R : ℕ → Prop, ¬ R (c.target j).length ∧
      ∀ s, v.Fits x L p c s → ∀ a, D s j a ↔ R a

def Starts (c : Cell m) : Prop :=
  L ≤ c.len ∧ (∀ i, v.rank i < v.depth → ∀ k, k < L → c.word i k = x i.succ k) ∧
    ∀ k, k < L → c.target k = x 0 k

variable (D : X → ℕ → ℕ → Prop)
  (hu : ∀ s j a b, D s j a → D s j b → a = b)
  (ho : ∀ s j a, D s j a → ∃ N, ∀ t, v.Same s t N → D t j a)

include hu ho in
theorem process (S : Finset (Fin m → Fin L → Bool)) :
    ∃ c, v.Starts x L c ∧ ∀ p ∈ S, v.Good x L D p c := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨⟨L,fun i => x i.succ,fun _ _ _ => false,x 0⟩,
      ⟨le_rfl,fun _ _ _ _ => rfl,fun _ _ => rfl⟩,fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert p S _ ih =>
    obtain ⟨c,⟨hc,hc1,hc2⟩,hs⟩ := ih
    by_cases h : ∃ s a, v.Fits x L p c s ∧ D s c.len a
    · obtain ⟨s,a,⟨h1,h2,h3⟩,ha⟩ := h
      obtain ⟨N,hN⟩ := ho s c.len a ha
      let c' : Cell m := ⟨c.len+N+1,v.raw s,v.col s,
        fun j => if j = c.len then List.replicate (a+1) false else c.target j⟩
      have hle : c.len < c'.len := by dsimp [c']; omega
      refine ⟨c',⟨by omega,fun i hi k hk => (h1 i hi k (by omega)).trans (hc1 i hi k hk),
        fun k hk => ?_⟩,?_⟩
      · simp [c',show k ≠ c.len by omega,hc2 k hk]
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl|hq
      · refine ⟨c.len,hle,fun b => b=a,by simp [c'],?_⟩
        intro t ht b
        have hb : D t c.len a := by
          apply hN
          have hn : N ≤ c'.len := by dsimp [c']; omega
          refine ⟨fun i hi k hk => (ht.1 i hi k (by omega)).symm,?_⟩
          intro i hi k hk j hj
          by_cases hk' : k < L
          · exact congrFun ((h2 i hi ⟨k,hk'⟩).trans (ht.2.1 i hi ⟨k,hk'⟩).symm) j
          · exact (ht.2.2 i hi k (by omega) (by omega) j (by omega)).symm
        exact ⟨fun h' => hu _ _ _ _ h' hb, fun h' => h'.symm ▸ hb⟩
      · obtain ⟨j,hj,R,hR,hforce⟩ := hs q hq
        refine ⟨j,by omega,R,by simpa [c',hj.ne] using hR,?_⟩
        intro t ht
        apply hforce t
        refine ⟨fun i hi k hk => (ht.1 i hi k (by omega)).trans (h1 i hi k hk), ht.2.1,?_⟩
        intro i hi k hl hk j hj
        exact (ht.2.2 i hi k hl (by omega) j (by omega)).trans (h3 i hi k hl hk j hj)
    · let c' := {c with len := c.len+1}
      have lift (q) (t) (ht : v.Fits x L q c' t) : v.Fits x L q c t :=
        ⟨fun i hi k hk => ht.1 i hi k (Nat.lt_succ_of_lt hk), ht.2.1,
          fun i hi k hl hk j hj => ht.2.2 i hi k hl (Nat.lt_succ_of_lt hk) j (Nat.lt_succ_of_lt hj)⟩
      refine ⟨c',⟨Nat.le_succ_of_le hc,hc1,hc2⟩,?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl|hq
      · exact ⟨c.len,Nat.lt_succ_self _,fun _ => False,id,fun t ht a =>
          ⟨fun ha => h ⟨t,a,lift _ _ ht,ha⟩,False.elim⟩⟩
      · obtain ⟨j,hj,R,hR,hforce⟩ := hs q hq
        exact ⟨j,Nat.lt_succ_of_lt hj,R,hR,fun t ht => hforce t (lift _ _ ht)⟩

include hu ho in
theorem settle_dense : DenseWords (v.Settles D) := by
  classical
  intro x L
  obtain ⟨c,⟨hc,hc1,hc2⟩,hforce⟩ := v.process x L D hu ho Finset.univ
  let y : Fin (m+1) → PrefixName := Fin.cases c.target fun i k =>
    if k < L then x i.succ k else
    if v.rank i < v.depth then c.word i k else
    List.ofFn (fun a : Fin c.len => c.mask i k a.val)
  refine ⟨y,c.len,hc,?_,?_⟩
  · intro i k hk
    cases i using Fin.cases with
    | zero => exact hc2 k hk
    | succ i => simp [y,hk]
  intro z hz
  have fit (p : Fin m → Fin L → Bool) (s : X) (hs : v.Reads z s c.len)
      (hp : ∀ i, v.rank i = v.depth → ∀ k : Fin L, v.pay s i k.val = p i k) :
      v.Fits x L p c s := by
    have hraw (i : Fin m) (hi : v.rank i ≤ v.depth) (k : ℕ) (hk : k < c.len) :
        v.raw s i k = y i.succ k := (hs i hi k hk).trans (hz _ k hk)
    refine ⟨?_,?_,?_⟩
    · intro i hi k hk
      rw [hraw i hi.le k hk]
      by_cases hl : k < L
      · simp [y,hl,hc1 i hi k hl]
      · simp [y,hl,hi]
    · intro i hi k
      unfold col
      rw [hraw i hi.le k.val (lt_of_lt_of_le k.isLt hc), hp _ hi k]
      simp [y,k.isLt]
    · intro i hi k hl hk j hj
      unfold col
      rw [hraw i hi.le k hk]
      simp only [y, Fin.cases_succ, ite_eq_right (Nat.not_lt_of_ge hl),
        ite_eq_right (show ¬ v.rank i < v.depth by omega)]
      exact columnWord_mask _ _ _ hj _
  refine ⟨c.len,?_⟩
  intro s hs
  let p := fun (i : Fin m) (k : Fin L) => v.pay s i k.val
  obtain ⟨j,hj,R,hR,hD⟩ := hforce p (Finset.mem_univ _)
  have h := hD s (fit p s hs (fun _ _ _ => rfl))
  refine ⟨j,?_,?_⟩
  · rw [h, hz 0 j hj]
    exact hR
  · intro t ht he a
    exact (h a).trans (hD t
      (fit p t ht (fun i hi k => (he i hi k.val (lt_of_lt_of_le k.isLt hc)).symm)) a).symm

end View
end InvariantsUniversality.SmoothFiber9416.JumpCode
