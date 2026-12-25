import IUGregoryActualBooleanRosterWords
import IUGregoryActualBooleanReadCore

universe u z

namespace InvariantsUniversality.HomogeneousHost
open Set Function
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {B : Type u} {K : Type z} [CompleteBooleanAlgebra B]
variable (X : BooleanRoster B K)

def BooleanRoster.readWord (R : BooleanRead B) (i : ℕ) (k : K) : Bool :=
  decide (X.bit i k∈R.yes)

def BooleanRoster.readRange (R : BooleanRead B) : Set (K→Bool) :=
  X.readWord R '' {i | X.live i∈R.yes}

theorem BooleanRoster.readRange_countable (R : BooleanRead B) :
    (X.readRange R).Countable := (to_countable _).image _

theorem BooleanRoster.read_exact {R : BooleanRead B} {i : ℕ} {r : K→Bool}
    (h : X.word i r∈R.yes) : X.readWord R i=r := by
  funext k
  have p : (if r k then X.bit i k else (X.bit i k)ᶜ)∈R.yes :=
    R.up h (iInf_le _ k)
  cases e : r k
  · have hp : (X.bit i k)ᶜ∈R.yes := by simpa [e] using p
    have np : X.bit i k∉R.yes := fun hn=>R.not_compl hn hp
    simp [readWord,np]
  · have hp : X.bit i k∈R.yes := by simpa [e] using p
    simp [readWord,hp]

private def rosterRowCover (i : ℕ) : Set B :=
  { (X.live i)ᶜ } ∪ range (fun r : X.possible=>X.word i r.val)

private theorem rosterRowCover_top (H : ∀ i,X.live i≤⨆ r : X.possible,X.word i r.val)
    (i : ℕ) : sSup (rosterRowCover X i)=⊤ := by
  rw [rosterRowCover,sSup_union,sSup_singleton,sSup_range]
  exact top_unique ((compl_sup_eq_top (x:=X.live i)).ge.trans (sup_le_sup_left (H i) _))

/-- Every countable subset of the ground support can be realized
together, keeping arbitrary other countable Boolean cover tests.
The obtained ground range contains no extra words outside the support. -/
theorem BooleanRoster.exists_read_between [Nontrivial B] (V : Set (K→Bool))
    (hV : V.Countable) (vS : V⊆X.possible)
    (H : ∀ i,X.live i≤⨆ r : X.possible,X.word i r.val)
    (G : ∀ r∈X.possible,X.hasWord r=⊤)
    (U : ℕ→Set B) (hU : ∀ n,sSup (U n)=⊤) :
    ∃ R : BooleanRead B,V⊆X.readRange R ∧ X.readRange R⊆X.possible ∧
      ∀ n,∃ q∈U n,q∈R.yes := by
  let _ : Countable V := hV.to_subtype
  let J := ℕ⊕(V⊕ℕ)
  let _ : Nonempty J := ⟨.inl 0⟩
  let C : J→Set B :=
    Sum.elim (rosterRowCover X)
      (Sum.elim (fun r : V=>range (fun i=>X.reads i r.val)) U)
  have hc (j : J) : sSup (C j)=⊤ := by
    rcases j with i|⟨r|n⟩
    · exact rosterRowCover_top X H i
    · change sSup (range (fun i=>X.reads i r.val))=⊤
      rw [sSup_range]
      exact G r.val (vS r.2)
    · exact hU n
  obtain ⟨e,he⟩:=exists_surjective_nat J
  obtain ⟨R,_,hR⟩:=exists_booleanRead_meeting (C∘e) (fun n=>hc (e n)) ⊤ top_ne_bot
  have hit (j : J) : ∃ q∈C j,q∈R.yes := by
    obtain ⟨n,rfl⟩:=he j
    exact hR n
  refine ⟨R,?_,?_,fun n=>hit (.inr (.inr n))⟩
  · intro r hr
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := hit (.inr (.inl ⟨r,hr⟩))
    exact ⟨i,R.up hi inf_le_left,X.read_exact (R.up hi inf_le_right)⟩
  · rintro _ ⟨i,ilive,rfl⟩
    obtain ⟨q,hq,hqR⟩:=hit (.inl i)
    rcases (show q∈rosterRowCover X i from hq) with dead|⟨r,rfl⟩
    · exact (R.not_compl ilive ((mem_singleton_iff.mp dead) ▸ hqR)).elim
    · exact (X.read_exact hqR).symm ▸ r.2

/-- Uncountable ground support gives two genuine reads satisfying
all the same countable tests with strictly comparable ranges. -/
theorem BooleanRoster.two_reads_of_uncountable [Nontrivial B]
    (unc : ¬X.possible.Countable)
    (H : ∀ i,X.live i≤⨆ r : X.possible,X.word i r.val)
    (G : ∀ r∈X.possible,X.hasWord r=⊤)
    (U : ℕ→Set B) (hU : ∀ n,sSup (U n)=⊤) :
    ∃ R₀ R₁ : BooleanRead B,X.readRange R₀⊂X.readRange R₁ ∧
      ∀ n,(∃ q∈U n,q∈R₀.yes) ∧ (∃ q∈U n,q∈R₁.yes) := by
  obtain ⟨R₀,_,s₀,h₀⟩:=X.exists_read_between ∅ countable_empty (empty_subset _) H G U hU
  obtain ⟨r,hr,hout⟩ : ∃ r∈X.possible,r∉X.readRange R₀ := by
    by_contra! h
    exact unc ((X.readRange_countable R₀).mono h)
  obtain ⟨R₁,s₁,_,h₁⟩:=X.exists_read_between (insert r (X.readRange R₀))
    ((X.readRange_countable R₀).insert r) (insert_subset hr s₀) H G U hU
  refine ⟨R₀,R₁,?_ ,fun n=>⟨h₀ n,h₁ n⟩⟩
  exact (ssubset_iff_subset_ne).mpr
    ⟨(subset_insert _ _).trans s₁,fun e=>hout (e.symm ▸ s₁ (mem_insert _ _))⟩

end
end InvariantsUniversality.HomogeneousHost
