import IUPrintedErasureDescentDiagonalStock
import Mathlib.MeasureTheory.Constructions.Polish.Basic

namespace InvariantsUniversality.Chapter4.Interval.ErasureReflection
open Set Function MeasureTheory Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3500000

theorem tape_eq_iff (x y : ℕ→ℕ) (n : ℕ) :
    tape x n=tape y n ↔ ∀ i<n,x i=y i := by
  induction n with
  | zero => simp [tape]
  | succ n ih =>
    simp only [tape,List.cons.injEq,ih]
    constructor
    · rintro ⟨h,hs⟩ i hi
      rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with hi|rfl
      · exact hs _ hi
      · exact h
    · intro h
      exact ⟨h _ (Nat.lt_succ_self _),fun i hi=>h _ (hi.trans (Nat.lt_succ_self _))⟩

/-- A witness point can read a finite parameter cylinder and, at once,
a finite descending word for that same parameter. -/
def SearchNode (F : (ℕ→ℕ)→RelCode) :=
  {u : List ℕ×List ℕ // ∃ p : ℕ→ℕ,
    tape p u.1.length=u.1 ∧ List.IsChain (decode (F p)) u.2}

instance (F : (ℕ→ℕ)→RelCode) : Countable (SearchNode F) :=
  Subtype.val_injective.countable

def SearchNext (F : (ℕ→ℕ)→RelCode) (v u : SearchNode F) : Prop :=
  ∃ i j,v.1.1=i::u.1.1 ∧ v.1.2=j::u.1.2

private theorem preserves_initial_chain (u : ℕ→List ℕ)
    (h : ∀ n,∃ j,u (n+1)=j::u n) {m n : ℕ} (hm : m≤n) {R : ℕ→ℕ→Prop} :
    List.IsChain R (u n)→List.IsChain R (u m) := by
  induction n,hm using Nat.le_induction with
  | base => exact id
  | succ n _ ih =>
    obtain ⟨j,hj⟩ := h n
    intro H
    rw [hj] at H
    exact ih H.tail

/-- An infinite branch in the countable search tree would give a
parameter p and an actual infinite descent for F(p). The witnesses
for finite nodes need not be coherent; continuity promotes their
eventually correct finite tests to the limiting parameter. -/
theorem searchNext_wf (F : (ℕ→ℕ)→RelCode) (hF : Continuous F)
    (hW : ∀ p,WellFounded (decode (F p))) : WellFounded (SearchNext F) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨seq,hSeq⟩
  choose pa digit hp hd using hSeq
  choose wit hTape hChain using fun n=>(seq n).2
  let len (n : ℕ) := (seq n).1.1.length
  have hLen (n : ℕ) : len (n+1)=len n+1 := by
    change (seq (n+1)).1.1.length=(seq n).1.1.length+1
    rw [hp]
    rfl
  have enough (n : ℕ) : n≤len n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [hLen]
      exact Nat.succ_le_succ ih
  have congr_at (n : ℕ) : ∀ k<len n,wit (n+1) k=wit n k := by
    apply (tape_eq_iff (wit (n+1)) (wit n) (len n)).mp
    have e := hTape (n+1)
    change tape (wit (n+1)) (len (n+1))=(seq (n+1)).1.1 at e
    rw [hLen,hp,tape,List.cons.injEq] at e
    exact e.2.trans (hTape n).symm
  let p (k : ℕ) := wit (k+1) k
  have hTail (k : ℕ) (n : ℕ) (h : k+1≤n) : wit n k=p k := by
    induction n,h using Nat.le_induction with
    | base => rfl
    | succ n hv ih =>
      exact (congr_at n k ((Nat.lt_of_succ_le hv).trans_le (enough n))).trans ih
  have hwit : Tendsto wit atTop (𝓝 p) := by
    apply tendsto_pi_nhds.mpr
    intro k
    have he : (fun n=>wit n k)=ᶠ[atTop] fun _=>p k :=
      (eventually_ge_atTop (k+1)).mono (fun n h=>hTail k n h)
    exact (tendsto_congr' he).mpr tendsto_const_nhds
  have hDesc (n : ℕ) : decode (F p) (digit (n+1)) (digit n) := by
    let S : Set (ℕ→ℕ) := {q | decode (F q) (digit (n+1)) (digit n)}
    have hS : IsClosed S := isClosed_eq
      ((continuous_apply (digit n)).comp ((continuous_apply (digit (n+1))).comp hF)) continuous_const
    have hs : ∀ᶠ i in atTop,wit i∈S :=
      (eventually_ge_atTop (n+2)).mono (fun i hi=>by
        have h := preserves_initial_chain (fun k=>(seq k).1.2) (fun k=>⟨digit k,hd k⟩)
          hi (hChain i)
        change List.IsChain (decode (F (wit i))) (seq (n+1+1)).1.2 at h
        rw [hd (n+1),hd n,List.isChain_cons_cons] at h
        exact h.1)
    exact hS.mem_of_tendsto hwit hs
  have e := wellFounded_iff_isEmpty_descending_chain.mp (hW p)
  exact e.false ⟨digit,hDesc⟩

def mapDescToSearch (F : (ℕ→ℕ)→RelCode) (p : ℕ→ℕ) (s : DescWords (F p)) : SearchNode F :=
  ⟨(tape p s.1.length,s.1),⟨p,by rw [tape_length],s.2⟩⟩

theorem mapDescToSearch_next (F : (ℕ→ℕ)→RelCode) (p : ℕ→ℕ)
    (s : DescWords (F p)) (n : ℕ) (hn : List.IsChain (decode (F p)) (n::s.1)) :
    SearchNext F (mapDescToSearch F p ⟨n::s.1,hn⟩) (mapDescToSearch F p s) :=
  ⟨p s.1.length,n,rfl,rfl⟩

/-- Diagonal boundedness for a family of well-founded relations:
the analytic family omits some well-founded relation. No ordinal
rank, external boundedness theorem, or uniform reflection premise. -/
theorem analytic_family_omits_WF {A : Set RelCode} (hA : AnalyticSet A)
    (hW : ∀ w∈A,WellFounded (decode w)) :
    ∃ w,WellFounded (decode w) ∧ w∉A := by
  rw [AnalyticSet] at hA
  rcases hA with hE|⟨F,hF,hRan⟩
  · let w : RelCode := fun _ _=>false
    refine ⟨w,?_ ,by simp [hE]⟩
    exact ⟨fun n=>Acc.intro n (fun m hm=>by cases hm)⟩
  · have wf := searchNext_wf F hF (fun p=>hW _ (hRan ▸ mem_range_self p))
    obtain ⟨code,hcode⟩ := Countable.exists_injective_nat (Option (SearchNode F))
    let w := encodedRel (SearchNext F) code
    refine ⟨w,encodedRel_wf wf hcode,?_⟩
    rw [←hRan]
    rintro ⟨p,hp⟩
    have notMap (p : ℕ→ℕ) (h : F p=w) : False := by
      have q : ∃ f : DescWords w→SearchNode F,
          ∀ s : DescWords w,∀ n (hn : List.IsChain (decode w) (n::s.1)),
            SearchNext F (f ⟨n::s.1,hn⟩) (f s) := by
        rw [←h]
        exact ⟨mapDescToSearch F p,mapDescToSearch_next F p⟩
      obtain ⟨f,hf⟩ := q
      exact encodedRel_noDescentMap wf hcode f hf
    exact notMap p hp

end
end InvariantsUniversality.Chapter4.Interval.ErasureReflection

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureReflection.analytic_family_omits_WF
