module
public import Regular13
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform
variable {b : Bool} {I α : Type} {n r : ℕ} {U : Set (α → ℂ)}

variable {J : Type} {P Q : (I → ℝ) → ℝ → Prop}

theorem Away.both (hp : Away P) (hq : Away Q) : Away (fun x t => P x t ∧ Q x t) := by
  classical
  obtain ⟨K,hK⟩ := hp
  obtain ⟨L,hL⟩ := hq
  refine ⟨K+L,fun x => ?_⟩
  obtain ⟨s,hs,h⟩ := hK x
  obtain ⟨v,hv,g⟩ := hL x
  refine ⟨s ∪ v,(Finset.card_union_le ..).trans (Nat.add_le_add hs hv),fun t ht => ?_⟩
  simp only [Finset.mem_union,not_or] at ht
  exact ⟨h t ht.1,g t ht.2⟩

theorem Away.all [Fintype J] {R : J → (I → ℝ) → ℝ → Prop}
    (h : ∀ j, Away (R j)) : Away (fun x t => ∀ j, R j x t) := by
  classical
  unfold Away at h
  choose K hK using h
  refine ⟨∑ j, K j,fun x => ?_⟩
  choose s hs h using fun j => hK j x
  refine ⟨Finset.univ.biUnion s, Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ =>
    hs j),fun t ht j => h j t fun hj => ht (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hj⟩)⟩

def jet (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | k+1 => deriv (jet f k)

theorem jet_form {f : (I → ℝ) → ℝ → ℝ} (h : MapR b f) (k : ℕ) :
    MapR b (fun x => jet (f x) k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.derive

def Clean (r : ℕ) (f : (I → ℝ) → ℝ → Space n) (x : I → ℝ) (t : ℝ) :=
  ∀ j, ∀ k : Fin (r+1), DifferentiableAt ℝ (jet (fun z => f x z j) k.val) t ∧
    Split (fun y s => jet (fun z => f y z j) (k.val+1) s < 0) x t

def Curve (b : Bool) (f : (I → ℝ) → ℝ → Space n) := ∀ j, MapR b (fun x t => f x t j)

theorem partition [Fintype I] (u : Scalar b) {f : (I → ℝ) → ℝ → Space n}
    (h : Curve b f) (r : ℕ) : Away (Clean r f) := by
  apply Away.all
  intro j
  apply Away.all
  intro k
  exact (regular u (F := fun x => jet (fun z => f x z j) k.val) (jet_form (f := fun x t => f x t j) (h j) k.val)).both
    (cuts u (P := fun y s => jet (fun z => f y z j) (k.val+1) s < 0)
      (MapR.negative (F := fun x => jet (fun z => f x z j) (k.val+1)) (jet_form (f := fun x t => f x t j) (h j) (k.val+1))))

variable {a d : ℝ} {f : (I → ℝ) → ℝ → Space n} {x : I → ℝ}

theorem jet_mono (h : ∀ t ∈ Ioo a d, Clean r f x t) (j : Fin n) (k : ℕ) (hk : k ≤ r) :
    MonotoneOn (jet (fun z => f x z j) k) (Ioo a d) ∨
    AntitoneOn (jet (fun z => f x z j) k) (Ioo a d) := by
  let g := jet (fun z => f x z j) k
  have diff : DifferentiableOn ℝ g (Ioo a d) := fun t ht =>
    (h _ ht j ⟨k,by omega⟩).1.differentiableWithinAt
  rcases fixed (P := fun y s => jet (fun z => f y z j) (k+1) s < 0)
    (x := x) (fun t ht => (h _ ht j ⟨k,by omega⟩).2) with H|H
  · exact .inr (antitoneOn_of_deriv_nonpos (convex_Ioo ..) diff.continuousOn
      (diff.mono interior_subset) fun t ht => (H t (interior_subset ht)).le)
  exact .inl (monotoneOn_of_deriv_nonneg (convex_Ioo ..) diff.continuousOn
    (diff.mono interior_subset) fun t ht => le_of_not_gt (H t (interior_subset ht)))

end EAC.ResultI.Count.HP.Uniform
end
