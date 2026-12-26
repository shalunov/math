import IU1636Square

/-! The successor palette reduction in the actual Boolean algebra.
Bounds for initial squares are mixed ordinals and the bound used to
decode a cell comes from its larger argument. -/
noncomputable section
namespace IU.Model1636
open Cardinal Order EastonGround DeltaCount IU1632 Set
variable {P : Type} [Preorder P] {ν : Cardinal.{0}}
local notation "K" => Stage (succ ν)
local notation "B" => PosetRO P

private theorem initial_size (hν : ℵ₀ ≤ ν) (z : K) : #(Iic z) ≤ ν := by
  rw [← Set.Iio_insert]
  exact mk_insert_le.trans
    ((add_le_add (Order.le_of_lt_succ (stage_initial_small z)) (one_lt_aleph0.le.trans hν)).trans_eq
      (Cardinal.add_eq_self hν))

/-- The complement of the cofinality event supplies a partition name for
an upper bound, simultaneously for all cells in the initial square. -/
private theorem initial_bounds (hν : ℵ₀ ≤ ν) (hp : Protects P K ν)
    (t : K → K → Index B K) (z : K) :
    ∃ r : Index B K, ∀ x y, x ≤ z → y ≤ z → ∀ b a,
      r.piece b ⊓ (t x y).piece a ≠ ⊥ → a ≤ b := by
  have : Nonempty K := ⟨z⟩
  let J := Iic z × Iic z
  have small : #J ≤ ν := by
    unfold J
    rw [mk_prod, lift_id]
    exact (mul_le_mul' (initial_size hν z) (initial_size hν z)).trans_eq
      (Cardinal.mul_eq_self hν)
  let F (j : J) := (t j.1.val j.2.val).piece
  let bad (b : K) := ⨆ j : J, ⨆ a : Ioi b, F j a.val
  have hb : (⨅ b, bad b) = ⊥ := hp J small F (fun _ => Index.total _)
    (fun _ _ _ h => Index.apart _ h)
  have full : ⊤ ≤ ⨆ b, (bad b)ᶜ := by rw [← compl_iInf,hb,compl_bot]
  obtain ⟨r,hr⟩ := Index.select (fun b => (bad b)ᶜ) full
  refine ⟨r,fun x y hx hy b a h => ?_⟩
  by_contra! hba
  have hl : (t x y).piece a ≤ bad b :=
    le_iSup_of_le ((⟨x,hx⟩,⟨y,hy⟩) : J) (le_iSup_of_le (⟨a,hba⟩ : Ioi b) le_rfl)
  have hs : r.piece b ≤ (bad b)ᶜ := (top_inf_eq _).ge.trans (hr b)
  exact h (bot_unique ((inf_le_inf hs hl).trans_eq compl_inf_eq_bot))

private theorem initial_palette (hν : ℵ₀ ≤ ν) (b : K) :
    ∃ (enc : K → Stage ν) (dec : Stage ν → K), ∀ a ≤ b, dec (enc a) = a := by
  classical
  obtain ⟨e⟩ := (Cardinal.le_def (Iic b) (Stage ν)).mp
    ((initial_size hν b).trans_eq (mk_ord_toType ν).symm)
  let last : Iic b := ⟨b,Set.self_mem_Iic⟩
  have : Nonempty (Iic b) := ⟨last⟩
  refine ⟨fun a => if h : a ≤ b then e ⟨a,Set.mem_Iic.mpr h⟩ else e last,
    fun i => (Function.invFun e i).val,fun a ha => ?_⟩
  dsimp only
  rw [dite_eq_left ha,Function.leftInverse_invFun e.injective]

private def singletonIndex {D A : Type} [CompleteBooleanAlgebra D] (a : A) : Index D A := by
  classical
  refine ⟨fun x => if x = a then ⊤ else ⊥,top_unique (le_iSup_of_le a (ite_eq_left rfl).ge),?_⟩
  intro x y h
  by_cases hx : x = a
  · rw [ite_eq_right (show y ≠ a from fun hy => h (hx.trans hy.symm))]
    exact disjoint_bot_right
  · rw [ite_eq_right hx]
    exact disjoint_bot_left

private def translated {D A C : Type} [CompleteBooleanAlgebra D] (f : A → C) (r : Index D A) :
    Index D C := r.mix fun a => singletonIndex (f a)

private theorem translated_at {D A C : Type} [CompleteBooleanAlgebra D] (f : A → C)
    (r : Index D A) (a : A) : r.piece a ≤ (translated f r).piece (f a) := by
  apply le_iSup_of_le a
  simp [singletonIndex]

/-- Compress the argument, the local bound, and the old label. Each nonzero
piece of the new label certifies all three components. -/
private theorem tagged (e : (K × K × K) ≃ K) (x : K) (b i : Index B K) :
    ∃ q : Index B K, ∀ j, q.piece j ≠ ⊥ →
      (e.symm j).1 = x ∧ q.piece j ≤ b.piece (e.symm j).2.1 ⊓ i.piece (e.symm j).2.2 := by
  classical
  have : Nonempty K := ⟨x⟩
  let good (j : K) :=
    if (e.symm j).1 = x then b.piece (e.symm j).2.1 ⊓ i.piece (e.symm j).2.2 else ⊥
  have full : ⊤ ≤ ⨆ j, good j := by
    calc
      ⊤ = ⨆ a, ⨆ k, b.piece a ⊓ i.piece k := by
        simp only [← inf_iSup_eq,i.total,inf_top_eq,b.total]
      _ ≤ ⨆ j, good j := iSup_le fun a => iSup_le fun k =>
        le_iSup_of_le (e (x,a,k)) (by simp [good])
  obtain ⟨q,hq⟩ := Index.select good full
  refine ⟨q,fun j hj => ?_⟩
  have h : q.piece j ≤ good j := (top_inf_eq _).ge.trans (hq j)
  unfold good at h
  split at h
  · exact ⟨by assumption,h⟩
  · exact (hj (bot_unique h)).elim

/-- A ν-color square in the extension suffices for all successor-valued
targets, with no requirement that the guest or its labels be ground data. -/
theorem successor_color_square (hν : ℵ₀ ≤ ν) (hp : Protects P K ν)
    (hs : ColorSquare P K (Stage ν)) : ColorSquare P K K := by
  have hK : ℵ₀ ≤ #K := (hν.trans (le_succ _)).trans_eq (mk_ord_toType _).symm
  have size : #(K × K × K) = #K := by
    simp only [mk_prod,lift_id,Cardinal.mul_eq_self hK]
  obtain ⟨e⟩ := Cardinal.eq.mp size
  choose enc dec hdec using initial_palette hν
  obtain ⟨F,hF⟩ := hs
  let win (i j : K) :=
    if (e.symm i).1 ≤ (e.symm j).1 then (e.symm j).2.1 else (e.symm i).2.1
  let out (i j : K) := translated (dec (win i j)) (F (e.symm i).2.2 (e.symm j).2.2)
  refine ⟨out,fun t => ?_⟩
  choose bound hb using initial_bounds hν hp t
  let input (x y : K) := (bound (max x y)).mix fun b => translated (enc b) (t x y)
  obtain ⟨f,g,hfg⟩ := hF input
  choose r hr using fun x => tagged e x (bound x) (f x)
  choose s hs' using fun y => tagged e y (bound y) (g y)
  refine ⟨r,s,fun x y i j a => ?_⟩
  let p := (r x).piece i ⊓ (s y).piece j ⊓ (t x y).piece a
  change p ≤ _
  by_cases hz : p = ⊥
  · rw [hz]
    exact bot_le
  have pr : p ≤ (r x).piece i := inf_le_left.trans inf_le_left
  have ps : p ≤ (s y).piece j := inf_le_left.trans inf_le_right
  obtain ⟨ex,hx⟩ := hr x i (fun h => hz (bot_unique (pr.trans_eq h)))
  obtain ⟨ey,hy⟩ := hs' y j (fun h => hz (bot_unique (ps.trans_eq h)))
  have hwin : p ≤ (bound (max x y)).piece (win i j) := by
    unfold win
    rw [ex,ey]
    split
    · next h => rw [max_eq_right h]; exact ps.trans (hy.trans inf_le_left)
    · next h => rw [max_eq_left (le_of_not_ge h)]; exact pr.trans (hx.trans inf_le_left)
  have ha : a ≤ win i j :=
    hb _ x y (le_max_left _ _) (le_max_right _ _) _ a
      (fun h => hz (bot_unique ((le_inf hwin inf_le_right).trans_eq h)))
  have hi : p ≤ (input x y).piece (enc (win i j) a) :=
    le_iSup_of_le (win i j) (le_inf hwin
      (inf_le_right.trans (translated_at (enc (win i j)) (t x y) a)))
  have hF' : p ≤ (F (e.symm i).2.2 (e.symm j).2.2).piece (enc (win i j) a) :=
    (le_inf (le_inf (pr.trans (hx.trans inf_le_right))
      (ps.trans (hy.trans inf_le_right))) hi).trans (hfg x y _ _ _)
  have h := hF'.trans (translated_at (dec (win i j)) _ _)
  rw [hdec _ _ ha] at h
  exact h

#print axioms successor_color_square
end IU.Model1636
