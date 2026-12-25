import IU1853PlanColors

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

variable {ι : Type} {a b : ℕ → ℕ} {P : (ι → BinNode) → BinNode → Prop}

variable {s : ℕ → ℕ}

/-- Rename the cells and narrow each cone. Every old coherence
condition on a product of the selected cells is retained. -/
theorem Rich.restrict {κ τ : Type} {T : ι → κ → BinNode}
    {G : (ι → κ) → (ι → BinNode) → Prop} (h : Rich s T G)
    (p : τ → κ) {U : ι → τ → BinNode} (he : ∀ i u, T i (p u) <+: U i u)
    {H : (ι → τ) → (ι → BinNode) → Prop}
    (hH : ∀ w z, G (fun i => p (w i)) z → H w z) : Rich s U H := by
  intro n
  obtain ⟨m,hm,M,hM,hcover,hG⟩ := h n
  let B (i : ι) (u : τ) := {v ∈ M i (p u) | U i u <+: v}
  refine ⟨m,hm,B,fun i u v hv => ⟨(hM i _ v hv.1).1,hv.2⟩,?_,?_⟩
  · intro i u v hv hp
    obtain ⟨z,hz,hvz⟩ := hcover i (p u) v hv ((he i u).trans hp)
    exact ⟨z,⟨hz,hp.trans hvz⟩,hvz⟩
  · intro w z hz
    exact hH w z (hG _ z (fun i => (hz i).1))

/-- Selected level with all inherited branch equations. -/
structure Layer (ι : Type) (s : ℕ → ℕ) where
  a : ℕ
  L : ℕ
  f : ι → BinNode → BinNode
  level : ∀ i x, List.length x = a → (f i x).length = s L
  G : (ι → BinNode) → (ι → BinNode) → Prop
  good : ∀ x, (∀ i, List.length (x i) = a) → G x (fun i => f i (x i))
  rich : Rich s (fun i (u : Front a) => f i u.val) (fun w z => G (fun i => (w i).val) z)

def Layer.initial (ι : Type) {s : ℕ → ℕ} (h0 : s 0 = 0) : Layer ι s where
  a := 0
  L := 0
  f := fun _ _ => []
  level := fun _ _ _ => h0.symm
  G := fun _ _ => True
  good := fun _ _ => trivial
  rich := by
    intro n
    exact ⟨n,le_rfl,fun _ _ => {z | z.length = s n},fun _ _ _ hz => ⟨hz,List.nil_prefix⟩,
      fun _ _ z hz _ => ⟨z,hz,List.prefix_rfl⟩,fun _ _ _ => trivial⟩

structure Layer.Next (P : (ι → BinNode) → BinNode → Prop) (A B : Layer ι s) : Prop where
  lt : A.L < B.L
  width : B.a = A.a + (s (A.L+1) - s A.L)
  child : ∀ i x, List.length x = B.a →
    A.f i (x.take A.a) ++ x.drop A.a <+: B.f i x
  inheritG : ∀ x z, (∀ i, List.length (x i) = B.a) → B.G x z →
    A.G (fun i => (x i).take A.a) z
  current : ∀ x z, (∀ i, List.length (x i) = B.a) → B.G x z →
    ∀ y : BinNode, y.length = s A.L → (P z y ↔ P (fun i => B.f i (x i)) y)

/-- Retain all successor words across the whole next gap and settle
simultaneously every section at the current selected level. -/
theorem Layer.extend [Finite ι] [Nonempty ι] (A : Layer ι s)
    (ih : OneHD ι) (hs : StrictMono s) (P : (ι → BinNode) → BinNode → Prop) :
    ∃ B : Layer ι s, Layer.Next P A B := by
  classical
  let k := A.a + (s (A.L+1) - s A.L)
  have hak : A.a ≤ k := Nat.le_add_right _ _
  let p (u : Front k) : Front A.a :=
    ⟨u.val.take A.a,(List.length_take ..).trans (min_eq_left (hak.trans_eq u.property.symm))⟩
  let T (i : ι) (u : Front k) := A.f i (p u).val ++ u.val.drop A.a
  have lengthT (i : ι) (u : Front k) : (T i u).length = s (A.L+1) := by
    unfold T
    rw [List.length_append,A.level _ _ (p u).property,List.length_drop,u.property]
    have hle : s A.L ≤ s (A.L+1) := hs.monotone (Nat.le_succ _)
    unfold k
    rw [Nat.add_sub_cancel_left,Nat.add_sub_of_le hle]
  have hT : Rich s T (fun w z => A.G (fun i => (p (w i)).val) z) :=
    A.rich.restrict p (fun _ _ => List.prefix_append _ _) (fun _ _ h => h)
  obtain ⟨d,hd,U,hu,C,hU⟩ := hT.stabilize ih hs lengthT (s A.L) P
  obtain ⟨m,hm,M,hM,hCov,hC⟩ := hU d
  have chooseRep (i : ι) (u : Front k) : ∃ v ∈ M i u,U i u <+: v :=
    hCov i u (U i u) (hu i u).1 List.prefix_rfl
  choose v hv hv' using chooseRep
  let f (i : ι) (x : BinNode) := if h : x.length = k then v i ⟨x,h⟩ else []
  have fe (i : ι) (u : Front k) : f i u.val = v i u := by
    simp only [f,dite_eq_left u.property]
  let G (x z : ι → BinNode) := A.G (fun i => (x i).take A.a) z ∧
    ∀ y : BinNode, y.length = s A.L → (P z y ↔ P (fun i => f i (x i)) y)
  have hfe (w : ι → Front k) : ∀ i, f i (w i).val ∈ M i (w i) :=
    fun i => (fe i (w i)).symm ▸ hv i (w i)
  have hg (x : ι → BinNode) (hx : ∀ i, (x i).length = k) : G x (fun i => f i (x i)) :=
    ⟨(hC _ _ (hfe (fun i => ⟨x i,hx i⟩))).1,fun _ _ => Iff.rfl⟩
  have hr : Rich s (fun i (u : Front k) => f i u.val) (fun w z => G (fun i => (w i).val) z) := by
    refine hU.restrict id (fun i u => ?_) ?_
    · rw [fe]
      exact hv' i u
    · intro w z hz
      exact ⟨hz.1,fun y hy => (hz.2 y hy).trans ((hC _ _ (hfe w)).2 y hy).symm⟩
  have level (i : ι) (x : BinNode) (hx : x.length = k) : (f i x).length = s m := by
    rw [show f i x = v i ⟨x,hx⟩ from fe i ⟨x,hx⟩]
    exact (hM i _ _ (hv i _)).1
  refine ⟨⟨k,m,f,level,G,hg,hr⟩,hd.trans hm,rfl,?_,fun _ _ _ h => h.1,fun _ _ _ h => h.2⟩
  intro i x hx
  let u : Front k := ⟨x,hx⟩
  change T i u <+: f i u.val
  rw [fe]
  exact (hu i u).2.trans (hv' i u)

#print axioms Rich.restrict
#print axioms Layer.extend

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL
