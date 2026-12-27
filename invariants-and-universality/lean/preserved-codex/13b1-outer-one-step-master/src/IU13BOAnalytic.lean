import IU13BONumbering

/-! The real in the candidate codes a relation on omega. An arbitrary
sequence of indices witnessing a branch is tested by a closed condition. -/
noncomputable section
namespace IU13B.Outer
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor IU13B.Search ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M} {g : Ground}
variable {a : Assignment} {e : Search.Enum} {v : ℕ → Second} {T Y : Z} {k : ℕ} {s : Stem}

def Walk (r : C) (z : ℕ → ℕ) := ∀ i, r (Nat.pair (z i) (z (i+1))) = true
def Ill (r : C) := ∃ z, Walk r z

theorem walks_closed : IsClosed {p : C × (ℕ → ℕ) | Walk p.1 p.2} := by
  let A (n i j : ℕ) : Set (C × (ℕ → ℕ)) :=
    {p | p.2 n ≠ i} ∪ {p | p.2 (n+1) ≠ j} ∪ {p | p.1 (Nat.pair i j) = true}
  have eq : {p : C × (ℕ → ℕ) | Walk p.1 p.2} = ⋂ n, ⋂ i, ⋂ j, A n i j := by
    ext p
    simp only [A,Walk,Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_union]
    constructor
    · intro h n i j
      by_cases a : p.2 n = i
      · by_cases b : p.2 (n+1) = j
        · exact .inr (by rw [← a,← b]; exact h n)
        · exact .inl (.inr b)
      · exact .inl (.inl a)
    · intro h n
      exact (h n (p.2 n) (p.2 (n+1))).resolve_left fun l => l.elim (· rfl) (· rfl)
  rw [eq]
  apply isClosed_iInter
  intro n
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  exact (((isClosed_discrete {k : ℕ | k ≠ i}).preimage
    ((continuous_apply (A := fun _ : ℕ => ℕ) n).comp continuous_snd)).union
    ((isClosed_discrete {k : ℕ | k ≠ j}).preimage
      ((continuous_apply (A := fun _ : ℕ => ℕ) (n+1)).comp continuous_snd))).union
    ((isClosed_discrete {b : Bool | b = true}).preimage
      ((continuous_apply (A := fun _ : ℕ => Bool) (Nat.pair i j)).comp continuous_fst))

theorem ill_analytic : MeasureTheory.AnalyticSet {r | Ill r} := by
  have eq : {r | Ill r} = Prod.fst '' {p : C × (ℕ → ℕ) | Walk p.1 p.2} := by
    ext r
    exact ⟨fun ⟨z,h⟩ => ⟨(r,z),h,rfl⟩,fun ⟨⟨s,z⟩,h,e⟩ => ⟨z,e ▸ h⟩⟩
  rw [eq]
  exact walks_closed.measurableSet.analyticSet_image measurable_fst

theorem ill_iff {D : Z} {u : ℕ → Z} (eq : range u = T)
    (tr : Tree a e v T) (edge : Edges T D) : Ill (link u D) ↔ ∃ w, Path T w := by
  constructor
  · rintro ⟨z,h⟩
    have l : Chain T D (u ∘ z) :=
      ⟨fun i => eq ▸ mem_range.mpr ⟨z i,rfl⟩,fun i => (link_at u D (z i) (z (i+1))).mp (h i)⟩
    obtain ⟨s,k,n,w,b,_,d,inc⟩ := sequence_words tr edge l
    have p := decode_chain tr l b d inc
    exact ⟨prepend (tag s k) (fun i => w i ⟨i,d i⟩),(path_iff tr _).mpr ⟨s,k,rfl,p⟩⟩
  · rintro ⟨w,h⟩
    obtain ⟨c,l⟩ := path_chain edge tr h
    have f (i) : ∃ j, u j = c i := mem_range.mp (eq.symm ▸ l.1 i)
    choose z hz using f
    refine ⟨z,fun i => (link_at _ _ _ _).mpr ?_⟩
    rw [hz,hz]
    exact l.2 i

theorem analytic_code (sep : Separates g.M) (rep : Replaces g.M)
    (mt : T ∈ g.M) (tr : Tree a e v T) (en : Lists e a) (cv : ∀ i, Dom a (v i)) :
    ∃ (u : ℕ → Z) (D : Z), seqCode u ∈ g.M ∧ range u = T ∧ D ∈ g.M ∧ Edges T D ∧
      tape (link u D) ∈ g.M ∧ (Bad a v ↔ Ill (link u D)) ∧
      (Ill (link u D) ↔ OldPath g.M T) ∧
      (¬ OldPath g.M T → ∃ F ∈ g.M, Ranking g.M T D F) := by
  obtain ⟨u,mu,eq⟩ := numbered_tree sep rep mt tr
  obtain ⟨D,md,edge⟩ := edges_mem sep mt
  have h := ill_iff eq tr edge
  exact ⟨u,D,mu,eq,md,edge,link_mem sep rep mu md,(bad_iff_path en tr cv).trans h.symm,
    h.trans (path_absolute sep rep mt tr),fun stop =>
      ranking_mem sep rep mt md fun c mc l => stop (old_of_chain sep rep mt tr edge c mc l)⟩

end IU13B.Outer
