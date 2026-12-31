import MartinLR.Weighted.Observer
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}

open Shift
variable {F : Table M} {U : Fn M} {g d₀ k₀ j₀ : N M}

theorem Family.line (f : Family F) (i : N M) : Inside (F i) :=
  graph_exists (f (Num.const _) (Num.norm (V.root M)))

theorem transpose (f : Family F) (k l : N M) :
    sigma l (fun j => sigma k (fun i => F i j)) = sigma k (fun i => sigma l (F i)) := by
  let Z := fun j => sigma k (fun i => F i j)
  have v : Inside Z := f.sums _
  apply D.ind (r:=fun p => sigma p Z = sigma k (fun i => sigma p (F i))) _ _ _ l
  · let r := Num.norm (V.root M)
    exact (sigmaD r (FnV.fixed v)).eq (sigmaD (F:=fun z i => sigma (asN M z) (F i)) (Num.const _)
      (sigmaD (F:=fun z : M.obj × M.obj => F (asN M z.2)) r.up
        (f (Num.norm (V.last (base M))).up (Num.norm (V.last (base M).up)))))
  · simp only [sigma0 v,sigma0 (f.line _)]
    exact (times_zero _).symm
  intro p h
  have y : Inside (fun i => sigma p (F i)) := graph_exists
    (sigmaD (F:=fun z => F (asN M z)) (Num.const _) (f (Num.norm (V.root M)).up (Num.norm (V.last _))))
  simp only [sigmaS v,sigmaS (f.line _)]
  rw [sigma_add y (f.col p),h]

def top (n j g w : N M) := Level n w ∧ look g w ≤ j
theorem topD (n j g : N M) : LocalPred M (top n j g) :=
  fun i => (levelD (Num.const _) i).and (((Num.const _).look i).le (Num.const _))

theorem top_count (u : Ordering n g) (j l : N M) :
    tally (top n j g) l ≤ j := by
  have d (w : N M) (e : Level n w) :
      look g w = S (IU823FO.cut (look g w) 1) := by
    obtain ⟨a,h⟩ := apart (u.1 w e).1
    rw [h,cut_plus,show (1:N M) = S 0 from rfl,sp,zp]
  apply (tally_card (topD n j g) l).le (segment_card j)
    (f:=fun i => IU823FO.cut (look g i) 1) (graph_exists (((Num.const g).look (Num.norm (V.root M))).cut (Num.const 1)))
  · intro i a
    exact Sle.mp (ll (.inl (d _ a.1.1).symm) a.1.2)
  intro i k a b e
  exact u.2 i k a.1.1 b.1.1 ((d i a.1.1).trans ((congrArg S e).trans (d k b.1.1).symm))

/-- Ordering g has weight U(g) and contributes to its first j words. -/
def entry (U : Fn M) (n j g w : N M) :=
  times (U g) (if top n j g w then 1 else 0)
def score (U : Fn M) (n j k w : N M) :=
  sigma k (fun g => entry U n j g w)

theorem entryD (u : Inside U) (n j : N M) : Family (entry U n j) :=
  by
    intro Γ A i k a r
    exact timesD ((FnV.fixed u).call a) (Num.cond (p:=fun z => top n j (i z) (k z)) ((levelD (Num.const _) r).and ((a.look r).le (Num.const _))) (Num.const _) (Num.const _))

theorem scoreIn (u : Inside U) (n j k : N M) : Inside (score U n j k) :=
  Family.sums (entryD u n j) k

theorem score_sum (u : Inside U) (o : ∀ i, i < k₀ → U i ≠ 0 → Ordering n i)
    (j l : N M) :
    sigma l (score U n j k₀) ≤ times j (sigma k₀ U) := by
  have d : Family (entry U n j) := entryD u n j
  unfold score
  rw [transpose d,←sigma_times _ u]
  apply sigma_mono (graph_exists (sigmaD (F:=fun z => entry U n j (asN M z)) (Num.const _)
    (d (Num.norm (V.root M)).up (Num.norm (V.last _))))) (mult_in u _)
  intro i t
  have a : Inside (fun w => if top n j i w then 1 else 0) :=
    graph_exists (Num.cond (topD n j i (Num.norm (V.root M))) (Num.const _) (Num.const _))
  unfold entry
  rw [sigma_times _ a,tally_eq,times_comm j]
  by_cases b : U i = 0
  · rw [b,times0,times0]
    exact refl _
  exact left_mono _ (top_count (o i t b) j l)


def three (M : Model) : N M := S (S 1)
def alphabet (n : N M) := S (lastWord n)
def aboveHalf (U : Fn M) (n j k d w : N M) :=
  Level n w ∧ pow d < ev (score U n j k w)
def smallList (U : Fn M) (n j k d : N M) :=
  tally (aboveHalf U n j k d) (alphabet n) ≤ times (three M) j

theorem halfD (u : Inside U) (n j k d : N M) : LocalPred M (aboveHalf U n j k d) := by
  intro Γ A i r
  let w := (FnV.fixed (scoreIn u n j k)).call r
  exact (levelD (Num.const _) r).and ((Num.const _).lt (w.add w))

/-- No truncation occurs on any array with twice its total ordering
weight bounded by three times the common denominator. -/
theorem no_truncation (u : Inside U) (o : ∀ i, i < k₀ → U i ≠ 0 → Ordering n i)
    (p : ev (sigma k₀ U) ≤ times (three M) (pow d₀)) (j : N M) :
    smallList U n j k₀ d₀ := by
  have z := score_sum u o j (alphabet n)
  have v := scoreIn u n j k₀
  have a : Inside (fun w => if aboveHalf U n j k₀ d₀ w then 1 else 0) :=
    graph_exists (Num.cond (halfD u n j k₀ d₀ (Num.norm (V.root M))) (Num.const _) (Num.const _))
  unfold smallList
  apply strip_power d₀
  rw [←tally_eq,←sigma_times _ a]
  apply ll (b:=sigma (alphabet n) (fun w => ev (score U n j k₀ w)))
  · apply sigma_mono (mult_in a _) (inside_add v v)
    intro w _
    split
    · rename_i r
      rw [times_one]
      exact le_of_lt r.2
    rw [times_zero]
    exact zle _
  unfold ev
  rw [sigma_add v v]
  apply ll (sum_mono z z)
  rw [←times_add,times_comm (pow d₀),times_comm (three M) j,←Grid.chain]
  exact left_mono _ p

/-- The full alphabet is used at the final dyadic cutoff. On ambient
arrays over the cutoff we can discard the entire overlong list. -/
def candidate (U : Fn M) (n j k d w : N M) :=
  Level n w ∧ (j = pow n ∨ (smallList U n j k d ∧ aboveHalf U n j k d w))

theorem candD (u : Inside U) (n j k d : N M) : LocalPred M (candidate U n j k d) := by
  intro Γ A i l
  exact (levelD (Num.const _) l).and (((Num.const j).eq (Num.const (pow n))).or
    (((Num.const _).le (Num.const _)).and (halfD u n j k d l)))

theorem candidate_count (u : Inside U) (n j k d : N M) :
    tally (candidate U n j k d) (alphabet n) ≤ times (three M) j := by
  have r : LocalPred M (candidate U n j k d) := candD u n j k d
  by_cases e : j = pow n
  · subst j
    apply ll ((tally_card r _).subset (level_count n) (fun _ a => a.1.1))
    rw [three,timesS]
    exact leQ _ _
  by_cases z : smallList U n j k d
  · exact ll (tally_mono r (halfD u n j k d) (fun _ _ a => (a.2.resolve_left e).2)) z
  exact (tally_card r _).subset (segment_card _) (fun _ a => (z (a.1.2.resolve_left e).1).elim)

end MartinLR.Weighted
