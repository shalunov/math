import IU13BTRead

/-! Each old bad tuple supplies arbitrarily wide admissible letters.
Distinguish it only from itself and the finite part of the graph already due. -/
noncomputable section
namespace IU13B.Search
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M}
variable {a : Assignment} {e : Enum} {v : ℕ → Second} {T : Z} {k : ℕ} {s : Stem}

theorem distinguish (H : Finset C) :
    ∃ d : ℕ, ∀ x ∈ H, ∀ y ∈ H, Same d x y → x = y := by
  have one (p : ↥H × ↥H) : ∃ i, p.1.val i = p.2.val i → p.1.val = p.2.val := by
    by_contra! h
    exact (h 0).2 (funext fun i => (h i).1)
  choose j hj using one
  refine ⟨Finset.univ.sup j + 1,fun x hx y hy l => ?_⟩
  let p : ↥H × ↥H := (⟨x,hx⟩,⟨y,hy⟩)
  exact hj p (l _ (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ p))))

theorem present (b : Second) :
    ∃ (k : ℕ) (x : Vec k), Function.Injective x ∧ candidate b.s x = b := by
  let eq := (Fintype.equivFin ↥b.H).symm
  let x : Vec (Fintype.card ↥b.H) := fun i => (eq i).val
  refine ⟨_,x,fun _ _ l => eq.injective (Subtype.ext l),?_⟩
  have p : (candidate b.s x).H = b.H := by
    ext z
    rw [candidate_iff]
    constructor
    · rintro ⟨i,rfl⟩
      exact (eq i).property
    · intro h
      obtain ⟨i,w⟩ := eq.surjective ⟨z,h⟩
      exact ⟨i,congrArg Subtype.val w⟩
  exact congrArg (Second.mk b.s) p

theorem offer {L : C → C} {x : Vec k} (inj : Function.Injective x)
    (en : Lists e a) (h : Respects L a) (cv : ∀ i, Dom a (v i))
    (bad : ∀ i, ¬ Second.Compatible L (candidate s x) (v i)) (i : ℕ) :
    ∃ f : Frame k, Good a e v s i f ∧ Reads f x (L ∘ x) := by
  let H := (Finset.univ.image x) ∪ ((Finset.range i).image fun l => (e l).1)
  obtain ⟨d,r⟩ := distinguish H
  let n := max d (max (i+1) (max (limit (v i).s) (v i).s.len))
  let f := approx n x (L ∘ x)
  have sm : Reads f x (L ∘ x) := reads_approx _ _ _
  have di : i < f.d := by change i < n; unfold n; omega
  have g : Enough (v i).s f.d := by change Enough _ n; unfold Enough n; omega
  have dn : d ≤ f.d := le_max_left _ _
  have hx (j : Fin k) : x j ∈ H := Finset.mem_union_left _ (Finset.mem_image_of_mem x
    (Finset.mem_univ j))
  have no := (reject_iff h (cv i) s (x := x) (y := L ∘ x) (fun _ => rfl)).mpr (bad i)
  refine ⟨f,⟨di,?_,?_,g,(finite_reject sm _ _ _ g).mpr no⟩,sm⟩
  · intro j l u
    apply inj
    apply r _ (hx j) _ (hx l)
    intro m hm
    have w := hm.trans_le dn
    rw [← (sm j).1 m w,← (sm l).1 m w,u]
  · intro j l hl u
    have hy : (e l).1 ∈ H :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l,Finset.mem_range.mpr hl,rfl⟩)
    have eq := r _ (hx j) _ hy (fun m hm =>
      ((sm j).1 m (hm.trans_le dn)).symm.trans (u m (hm.trans_le dn)))
    have label := h (x j) (e l).2 ((en _ _).mpr ⟨l,eq.symm,rfl⟩)
    intro m hm
    exact ((sm j).2 m (hm.trans di)).trans (congrFun label m)

theorem old_offer {g : Ground} (l : Inputs g a e v) (w : OldBad g.M a v) :
    ∃ (s : Stem) (k : ℕ) (x y : Vec k), rows x y ∈ g.M ∧
      ∀ i, ∃ f : Frame k, Good a e v s i f ∧ Reads f x y := by
  obtain ⟨b,mb,L,r,m,bad⟩ := w
  obtain ⟨k,x,inj,eq⟩ := present b
  have hx (j : Fin k) : x j ∈ b.H := by
    have h := (candidate_iff b.s x _).mpr ⟨j,rfl⟩
    rwa [eq] at h
  exact ⟨b.s,k,x,L ∘ x,rows_mem g (fun j => mb _ (hx j)) (fun j => m _ (hx j)),
    offer inj l.lists r l.cover (by rwa [eq])⟩

end IU13B.Search
