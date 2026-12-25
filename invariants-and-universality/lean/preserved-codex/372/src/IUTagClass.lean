import IUTagged
import IUCountable

/-! Classifying the reverse observer on every valid code. At each rank give
each position infinitely many copies. Then every occurring value has a
countably infinite fiber, regardless of the original repetitions. -/
open Set Function
namespace InvariantsUniversality.ShaniFilter
namespace RankCode
noncomputable section

private abbrev Copies := ℕ × ℕ
private abbrev Nodes := ℕ × Copies
private abbrev Layers := ℕ → Copies → Copies → ℕ → Bool

private theorem matchCopies {V : Type} {u v : ℕ → V} (h : range u = range v) :
    ∃ σ : Equiv.Perm Copies, ∀ x : Copies, u x.1 = v (σ x).1 := by
  let f : Copies → range u := fun x => ⟨u x.1, mem_range_self _⟩
  let g : Copies → range u := fun x => ⟨v x.1, h.symm.subset (mem_range_self _)⟩
  have eq (z : range u) : Nonempty ({x // f x = z} ≃ {x // g x = z}) := by
    obtain ⟨i, hi⟩ := z.property
    obtain ⟨j, hj⟩ := h.subset z.property
    have : Infinite {x // f x = z} :=
      Infinite.of_injective (fun k : ℕ => (⟨(i,k),Subtype.ext hi⟩ : {x // f x = z}))
        fun _ _ e => congrArg (fun x => x.val.2) e
    have : Infinite {x // g x = z} :=
      Infinite.of_injective (fun k : ℕ => (⟨(j,k),Subtype.ext hj⟩ : {x // g x = z}))
        fun _ _ e => congrArg (fun x => x.val.2) e
    exact nonempty_equiv_of_countable
  let e := fun z => (eq z).some
  exact ⟨Equiv.ofFiberEquiv e, fun x => congrArg Subtype.val (Equiv.ofFiberEquiv_map e x).symm⟩

private def Maps (g h : Layers) (σ : ℕ → Equiv.Perm Copies) :=
  ∀ j x y i, g j x y i = h j (σ j x) (σ (j+1) y) i

private def nodes : ℕ ≃ Nodes := nonempty_equiv_of_countable.some

/-- A nullary flag distinguishes a printed level from the single default.
Unary predicates record ranks. Binary predicates read adjacent ranks. -/
private def bit (g : Layers) : (k : ℕ) → ℕ → (Fin k → Nodes) → Bool
  | 0, _, _ => true
  | 1, i, t => decide ((t 0).1 = i)
  | 2, i, t => if (t 1).1 = (t 0).1 + 1 then g (t 0).1 (t 0).2 (t 1).2 i else false
  | _+3, _, _ => false

private def encode (g : Layers) : Table := fun ⟨k,i,t⟩ => bit g k i (nodes ∘ t)

private theorem encodeMeas : Measurable encode := by
  apply Measurable.of_eval
  rintro ⟨k,i,t⟩
  match k with
  | 0 | 1 | _+3 => exact measurable_const
  | 2 =>
    simp only [encode, bit]
    split
    · exact measurable_id.eval.eval.eval.eval
    · exact measurable_const

private theorem toIso {g h : Layers} {σ : ℕ → Equiv.Perm Copies} (hm : Maps g h σ) :
    Iso (encode g) (encode h) := by
  let e : Equiv.Perm Nodes :=
    ⟨fun p => (p.1, σ p.1 p.2), fun p => (p.1, (σ p.1).symm p.2),
      fun p => by simp, fun p => by simp⟩
  have H (k i) (t : Fin k → Nodes) : bit g k i t = bit h k i (e ∘ t) := by
    match k with
    | 0 | 1 | _+3 => rfl
    | 2 =>
      simp only [bit, comp_apply, e, Equiv.coe_fn_mk]
      split
      · rename_i eq
        rw [eq]
        exact hm _ _ _ _
      · rfl
  refine ⟨nodes.symm.permCongr e, fun k i t => ?_⟩
  simpa only [encode, Equiv.permCongr_apply, Equiv.symm_symm, Function.comp_def,
    Equiv.apply_symm_apply] using H k i (nodes ∘ t)

private theorem fromIso {g h : Layers} (hi : Iso (encode g) (encode h)) :
    ∃ σ : ℕ → Equiv.Perm Copies, Maps g h σ := by
  obtain ⟨τ, ht⟩ := hi
  let e := nodes.permCongr τ
  have H (k i) (t : Fin k → Nodes) : bit g k i t = bit h k i (e ∘ t) := by
    simpa only [encode, e, Equiv.permCongr_apply, Function.comp_def,
      Equiv.apply_symm_apply] using ht k i (nodes.symm ∘ t)
  let v (j : ℕ) (x : Copies) := (e (j,x)).2
  have he (j x) : e (j,x) = (j,v j x) := by
    refine Prod.ext ?_ rfl
    simpa [bit] using (H 1 j (fun _ => (j,x))).symm
  have bij (j : ℕ) : Bijective (v j) := by
    constructor
    · intro x y eq
      have : e (j,x) = e (j,y) := by rw [he, he, eq]
      exact congrArg Prod.snd (e.injective this)
    · intro y
      obtain ⟨⟨k,x⟩, hx⟩ := e.surjective (j,y)
      rw [he] at hx
      cases hx
      exact ⟨x, rfl⟩
  refine ⟨fun j => Equiv.ofBijective _ (bij j), ?_⟩
  intro j x y i
  let t : Fin 2 → Nodes := fun k => if k = 0 then (j,x) else (j+1,y)
  simpa [t, bit, he] using H 2 i t

variable {n : ℕ}

private def tail (p : Level (n+2)) : Level (n+1) :=
  ⟨fun i => p.val i.castSucc, p.property.1⟩

private def matrix (p : Level (n+2)) : Mat := p.val (Fin.last (n+1))

private theorem incid (p : Level (n+2)) (i j : ℕ) :
    entries (tail p) j ∈ entries p i ↔ matrix p i j = true :=
  selected (consistent (tail p).property p.property.2) j i

private theorem covered (p : Level (n+2)) :
    ⋃₀ range (entries p) = range (entries (tail p)) := by
  ext v
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, j, _, rfl⟩
    exact mem_range_self _
  · rintro ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := p.property.2.2.1 j
    exact ⟨_, mem_range_self i, (incid p i j).mpr hi⟩

/-- Read the tower from the top down, recording row bits at the bottom. -/
private def layers : (n : ℕ) → Level (n+1) → Layers
  | 0, p => fun j x _ i => if j = 0 then entries p x.1 i else false
  | n+1, p => fun j x y i =>
    match j with
    | 0 => matrix p x.1 y.1
    | k+1 => layers n (tail p) k x y i

private theorem layersMeas (n : ℕ) : Measurable (layers n) := by
  induction n with
  | zero =>
    refine .of_eval fun j => .of_eval fun x => .of_eval fun y => .of_eval fun i => ?_
    simp only [layers]
    split
    · exact measurable_subtype_coe.eval.eval.eval
    · exact measurable_const
  | succ n ih =>
    have ht : Measurable (tail (n := n)) :=
      Measurable.subtype_mk (.of_eval fun _ => measurable_subtype_coe.eval)
    refine .of_eval fun j => .of_eval fun x => .of_eval fun y => .of_eval fun i => ?_
    cases j with
    | zero =>
      change Measurable (fun p : Level (n+2) => p.val (Fin.last (n+1)) x.1 y.1)
      exact measurable_subtype_coe.eval.eval.eval
    | succ j => exact (ih.comp ht).eval.eval.eval.eval

private theorem matchLayers {p q : Level (n+1)} (h : range (entries p) = range (entries q)) :
    ∃ σ : ℕ → Equiv.Perm Copies, Maps (layers n p) (layers n q) σ ∧
      ∀ x : Copies, entries p x.1 = entries q (σ 0 x).1 := by
  induction n with
  | zero =>
    obtain ⟨e, he⟩ := matchCopies h
    refine ⟨fun _ => e, ?_, he⟩
    intro j x y i
    simp only [layers, he]
  | succ n ih =>
    obtain ⟨e, he⟩ := matchCopies h
    have eq := (covered p).symm.trans ((congrArg sUnion h).trans (covered q))
    obtain ⟨σ, hm, ht⟩ := ih eq
    let τ : ℕ → Equiv.Perm Copies
      | 0 => e
      | j+1 => σ j
    refine ⟨τ, ?_, he⟩
    rintro (_ | j) x y i
    · change matrix p x.1 y.1 = matrix q (e x).1 (σ 0 y).1
      apply Bool.eq_iff_iff.mpr
      rw [← incid, ← incid, he, ht]
    · exact hm j x y i

private theorem readLayers {p q : Level (n+1)} {σ : ℕ → Equiv.Perm Copies}
    (h : Maps (layers n p) (layers n q) σ) (x : Copies) :
    entries p x.1 = entries q (σ 0 x).1 := by
  induction n generalizing σ x with
  | zero =>
    funext i
    exact h 0 x (0,0) i
  | succ n ih =>
    have hm : Maps (layers n (tail p)) (layers n (tail q)) (fun j => σ (j+1)) :=
      fun j => h (j+1)
    have hv (y : Copies) : entries (tail p) y.1 = entries (tail q) (σ 1 y).1 := ih hm y
    have hb (y : Copies) : matrix p x.1 y.1 = matrix q (σ 0 x).1 (σ 1 y).1 :=
      h 0 x y 0
    ext z
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨_, (hb (j,0)).symm.trans hj, (hv (j,0)).symm⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨y, hy⟩ := (σ 1).surjective (j,0)
      have e := hb y
      have v := hv y
      rw [hy] at e v
      exact ⟨_, e.trans hj, v⟩

private theorem classifyLevel (n : ℕ) :
    ∃ c : Level n → Layers, Measurable c ∧
      ∀ p q, shRel p q ↔ Iso (encode (c p)) (encode (c q)) := by
  cases n with
  | zero =>
    exact ⟨fun _ => fun _ _ _ _ => false, measurable_const, fun _ _ =>
      ⟨fun _ => isoEquiv.refl _, fun _ => trivial⟩⟩
  | succ n =>
    refine ⟨layers n, layersMeas n, fun p q => ⟨?_, ?_⟩⟩
    · intro h
      obtain ⟨_, hm, _⟩ := matchLayers (p := p) (q := q) h
      exact toIso hm
    · intro h
      obtain ⟨σ, hm⟩ := fromIso h
      change range (entries p) = range (entries q)
      ext z
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨_, (readLayers hm (i,0)).symm⟩
      · rintro ⟨i,rfl⟩
        obtain ⟨x,hx⟩ := (σ 0).surjective (i,0)
        exact ⟨_, by have e := readLayers hm x; rw [hx] at e; exact e⟩

end
end RankCode

open RankCode in
theorem tagged_classifiable (n : ℕ) : Classifiable (@taggedRel n) := by
  obtain ⟨c, hm, hc⟩ := classifyLevel n
  let f : Tagged n → Table := Sum.elim (fun _ => fun _ => false) (encode ∘ c)
  refine ⟨f, measurable_fun_sum measurable_const (encodeMeas.comp hm), ?_⟩
  rintro (_ | p) (_ | q)
  · exact ⟨fun _ => isoEquiv.refl _, fun _ => trivial⟩
  · exact ⟨False.elim, fun ⟨σ,h⟩ => Bool.noConfusion
      (show false = true from h 0 0 (fun _ => 0))⟩
  · exact ⟨False.elim, fun ⟨σ,h⟩ => Bool.noConfusion
      (show true = false from h 0 0 (fun _ => 0))⟩
  · exact hc p q

end InvariantsUniversality.ShaniFilter
