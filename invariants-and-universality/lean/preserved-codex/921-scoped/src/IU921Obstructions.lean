import IU921CategoryProjection
open Set
namespace InvariantsUniversality.TypicalConstantSelection

abbrev Duo := Word × Word
abbrev Tree := Duo → Prop
def trace2 (x w : Baire) (n : ℕ) : Duo := (pref x n,pref w n)
def cut (p : Duo) (i : ℕ) : Duo := (p.1.take i,p.2.take i)
def Grows (p q : Duo) : Prop := p.1 <+: q.1 ∧ p.2 <+: q.2 ∧
    p.1.length < q.1.length ∧ q.1.length = q.2.length

theorem cut_trace (x w : Baire) {n i : ℕ} (h : i ≤ n) :
    cut (trace2 x w n) i = trace2 x w i := by simp [cut,trace2,ptake _ h]

theorem trace_grows (x w : Baire) {n i : ℕ} (h : i < n) :
    Grows (trace2 x w i) (trace2 x w n) :=
  ⟨pref_mono _ h.le,pref_mono _ h.le,by simpa [trace2],by simp [trace2]⟩

theorem trace_limit (p : ℕ → Duo) (h : ∀ n, Grows (p n) (p (n+1)))
    (h0 : (p 0).1.length = (p 0).2.length) :
    ∃ x w : Baire, ∀ n, n ≤ (p n).1.length ∧ p n = trace2 x w (p n).1.length := by
  have hl (n : ℕ) : n ≤ (p n).1.length := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact ih.trans_lt (h n).2.2.1
  have eq (n : ℕ) : (p n).1.length = (p n).2.length := by
    cases n with
    | zero => exact h0
    | succ n => exact (h n).2.2.2
  obtain ⟨x,hx⟩ := union_words (fun n => (p n).1) (fun n => (h n).1) hl
  obtain ⟨w,hw⟩ := union_words (fun n => (p n).2) (fun n => (h n).2.1)
    (fun n => (hl n).trans_eq (eq n))
  exact ⟨x,w,fun n => ⟨hl n, Prod.ext (hx n).symm (by
    change _ = pref w (p n).1.length
    rw [eq,hw])⟩⟩

/-- A prefix witness may be prolonged by any positive number of places. -/
def Valid (T : Tree) (u v s : Word) (p : Duo) : Prop :=
  (u.length ≤ p.1.length → p.1.take u.length = u) ∧
  (v.length ≤ p.1.length → p.2.take v.length = v) ∧
  (s.length ≤ p.1.length → p.1.take s.length = s) ∧
  ∀ i < p.1.length+1, T (cut p i)

def Realized (T : Tree) (u v s : Word) : Prop :=
  ∃ x w : Baire, (x,w) ∈ body T ∧ pref x u.length = u ∧
    pref w v.length = v ∧ pref x s.length = s

theorem valid_limit {T : Tree} {u v s : Word} (p : ℕ → Duo)
    (h : ∀ n, Grows (p n) (p (n+1))) (hv : ∀ n, Valid T u v s (p n))
    (h0 : (p 0).1.length = (p 0).2.length) : Realized T u v s := by
  obtain ⟨x,w,hp⟩ := trace_limit p h h0
  have a (n : ℕ) : (p n).1.take n = pref x n :=
    (congrArg (fun q : Duo => q.1.take n) (hp n).2).trans (ptake _ (hp n).1)
  have b (n : ℕ) : (p n).2.take n = pref w n :=
    (congrArg (fun q : Duo => q.2.take n) (hp n).2).trans (ptake _ (hp n).1)
  refine ⟨x,w,fun n => ?_, (a _).symm.trans ((hv _).1 (hp _).1),
    (b _).symm.trans ((hv _).2.1 (hp _).1), (a _).symm.trans ((hv _).2.2.1 (hp _).1)⟩
  have hh := (hv n).2.2.2 n (Nat.lt_succ_of_le (hp n).1)
  unfold cut at hh
  rw [a,b] at hh
  exact hh

def query (m : ℕ) (p : Duo) (i : ℕ) : Word :=
  if m = 0 then p.1.take i else decodeD (p.1.getD i 0)

def Accept (N : Tree) (m : ℕ) (p : Duo) (i : ℕ) : Prop :=
  (m = 0 → N (cut p i)) ∧
  (m ≠ 0 → (query m p i).length = m ∧ i ≤ (query m p i).getD (m-1) 0)

theorem local_test (N : Tree) (m : ℕ) (x w : Baire) {i n : ℕ} (hi : i < n) :
    query m (trace2 x w n) i = query m (trace2 x w (i+1)) i ∧
    (Accept N m (trace2 x w n) i ↔ Accept N m (trace2 x w (i+1)) i) := by
  have e : query m (trace2 x w n) i = query m (trace2 x w (i+1)) i := by
    simp only [query,trace2,ptake x hi.le,ptake x (Nat.le_succ i),
      pref_getD x 0 hi,pref_getD x 0 (Nat.lt_succ_self i)]
  exact ⟨e,by rw [Accept,Accept,e,cut_trace _ _ hi.le,cut_trace _ _ (Nat.le_succ _)]⟩

/-- Mode zero follows the complementary projection. Mode k+1 tests unbounded
values at coordinate k among the admitted prefixes of length k+1. -/
def Safe (N : Tree) (B : Word → Prop) : Prop :=
  ∀ (m : ℕ) (x w : Baire), ¬∀ i,
    Accept N m (trace2 x w (i+1)) i ∧ B (query m (trace2 x w (i+1)) i)

theorem realized_safe {S K : Set Baire} {T N : Tree} {u v : Word}
    (hn : ∀ x, x ∈ Sᶜ ↔ ∃ w : Baire, ∀ n, N (pref x n,pref w n))
    (hk : IsCompact K) (hs : K ⊆ S)
    (ha : {x : Baire | ∃ w, (x,w) ∈ body T ∧ pref x u.length = u ∧
      pref w v.length = v} ⊆ K) : Safe N (Realized T u v) := by
  intro m x w h
  have hits (i : ℕ) : ∃ z ∈ K,
      pref z (query m (trace2 x w (i+1)) i).length = query m (trace2 x w (i+1)) i := by
    obtain ⟨z,t,hb,hu,hv,he⟩ := (h i).2
    exact ⟨z,ha ⟨t,hb,hu,hv⟩,he⟩
  by_cases hm : m = 0
  · have neg : x ∈ Sᶜ := (hn x).mpr ⟨w,fun i => by
      have e := (h i).1.1 hm
      rw [cut_trace _ _ (Nat.le_succ _)] at e
      exact e⟩
    apply neg
    apply hs
    rw [← hk.isClosed.closure_eq]
    apply mem_closure_iff_nhds.mpr
    intro U hu
    obtain ⟨i,hi⟩ := patch hu
    obtain ⟨z,hz,he⟩ := hits i
    simp only [query,hm,ite_true,trace2,ptake x (Nat.le_succ i),plen] at he
    exact ⟨z,hi (by rw [pcyl]; exact he),hz⟩
  · obtain ⟨b,hb⟩ := (hk.image (continuous_apply (m-1))).finite_of_discrete.bddAbove
    obtain ⟨z,hz,he⟩ := hits (b+1)
    obtain ⟨hl,hle⟩ := (h (b+1)).1.2 hm
    rw [hl] at he
    rw [← he,pref_getD z 0 (show m-1 < m by omega)] at hle
    exact Nat.not_succ_le_self b (hle.trans (hb (mem_image_of_mem _ hz)))

end InvariantsUniversality.TypicalConstantSelection
