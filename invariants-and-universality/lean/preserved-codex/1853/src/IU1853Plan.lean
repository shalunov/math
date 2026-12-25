import IU1853CarrierHDHL

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

variable {ι : Type} {a b : ℕ → ℕ} {P : (ι → BinNode) → BinNode → Prop}

/-- A synchronized sequence of strong levels on the selected words.
At each step a grows by the complete number of bits of the next
ambient split at the chosen root level. -/
structure Route (ι : Type) (s : ℕ → ℕ) where
  a : ℕ → ℕ
  L : ℕ → ℕ
  f : ℕ → ι → BinNode → BinNode
  a0 : a 0 = 0
  L0 : L 0 = 0
  ha : StrictMono a
  hL : StrictMono L
  width : ∀ n, a (n+1) = a n + (s (L n+1) - s (L n))
  level : ∀ n i x, List.length x = a n → (f n i x).length = s (L n)
  child : ∀ n i x, List.length x = a (n+1) →
    f n i (x.take (a n)) ++ x.drop (a n) <+: f (n+1) i x

noncomputable def Route.push {s : ℕ → ℕ} (R : Route ι s) (i : ι) (x : BinNode) : BinNode := by
  classical
  exact if h : InTree R.a x then R.f (Classical.choose h) i x else []

theorem Route.push_eq {s : ℕ → ℕ} (R : Route ι s) (i : ι)
    {n : ℕ} {x : BinNode} (hx : x.length = R.a n) : R.push i x = R.f n i x := by
  have ht : InTree R.a x := ⟨n,hx⟩
  have e := R.ha.injective ((Classical.choose_spec ht).symm.trans hx)
  simp only [Route.push,dite_eq_left ht,e]

/-- Simultaneous level matrices indexed by every live child in
each coordinate. Heights are measured by the actual schedule. -/
def Rich {κ : Type} (s : ℕ → ℕ) (T : ι → κ → BinNode)
    (G : (ι → κ) → (ι → BinNode) → Prop) : Prop :=
  ∀ n : ℕ, ∃ m ≥ n, ∃ M : ι → κ → Set BinNode,
    (∀ i u, ∀ z ∈ M i u, z.length = s m ∧ T i u <+: z) ∧
    (∀ i u, ∀ x : BinNode, x.length = s n → T i u <+: x → ∃ z ∈ M i u, x <+: z) ∧
    ∀ x z, (∀ i,z i ∈ M i (x i)) → G x z

#print axioms Route.push_eq

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL
