import MBV.TailUpper

/-! Changing the index set of a tuple of graph names. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P V I J K : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

/-- The very same relation name is still an embedding on a smaller piece. -/
theorem EmbeddingAt.shrink {L : V → PSet.{u}} {c d : B} {X Y E : N}
    (h : EmbeddingAt L c X Y E) (hd : d ≤ c) : EmbeddingAt L d X Y E := by
  refine ⟨hd.trans h.dom,fun x => hd.trans (h.total x),?_,?_,?_⟩
  · intro x z w
    exact (inf_le_inf (inf_le_inf hd le_rfl) le_rfl).trans (h.fibre x z w)
  · intro x y ne z w
    exact (inf_le_inf (inf_le_inf hd le_rfl) le_rfl).trans (h.injective x y ne z w)
  · intro x y z w
    simpa only [← inf_assoc,inf_eq_left.mpr hd] using congrArg (d ⊓ ·) (h.signs x y z w)

/-- Decide the index for A first, then for its complement. Both halves
of the resulting tuple use the latter refinement. -/
theorem TupleCover.splice {d : B} (b : I → Cardinal.{u}) (A : Set I)
    (h : TupleCover P J (fun i : A => b i.val) ⊤)
    (k : TupleCover P K (fun i : (Aᶜ : Set I) => b i.val) d) :
    TupleCover P (J × K) b d := by
  classical
  obtain ⟨D,hD,coverD⟩ := h
  obtain ⟨F,hF,coverF⟩ := k
  let glue (u : A → N) (v : (Aᶜ : Set I) → N) (i : I) :=
    if hi : i ∈ A then u ⟨i,hi⟩ else v ⟨i,hi⟩
  refine ⟨fun jk => glue (D jk.1) (F jk.2),?_,?_⟩
  · intro jk i
    by_cases hi : i ∈ A
    · simp only [glue,dite_eq_left hi]
      exact hD jk.1 ⟨i,hi⟩
    · simp only [glue,dite_eq_right hi]
      exact hF jk.2 ⟨i,hi⟩
  intro c U hU p hd hc
  obtain ⟨q,hq,j,g,hg⟩ := coverD c (fun i => U i.val) (fun i => hU i.val) p le_top hc
  obtain ⟨r,hr,z,w,hw⟩ := coverF c (fun i => U i.val) (fun i => hU i.val) q
    ((condition_mono hq).trans hd) ((condition_mono hq).trans hc)
  refine ⟨r,hr.trans hq,(j,z),glue g w,?_⟩
  intro i
  by_cases hi : i ∈ A
  · simp only [glue,dite_eq_left hi]
    exact (hg ⟨i,hi⟩).shrink (condition_mono hr)
  · simp only [glue,dite_eq_right hi]
    exact hw ⟨i,hi⟩

/-- Fill omitted coordinates by the empty graph. Pull the fixed host
family and the simultaneous embedding names back along the same injection. -/
theorem TupleCover.pull {d : B} {b : I → Cardinal.{u}} {a : K → Cardinal.{u}}
    (h : TupleCover P J b d) (f : K → I) (inj : Function.Injective f)
    (eq : ∀ k, b (f k) = a k) : TupleCover P J a d := by
  have ha : a = b ∘ f := funext fun k => (eq k).symm
  subst a
  obtain ⟨D,hD,cover⟩ := h
  refine ⟨fun j k => D j (f k),fun j k => hD j (f k),?_⟩
  intro c U hU p hd hc
  let X := Function.extend f U (fun _ => (empty : N))
  have lookup (k : K) : X (f k) = U k := inj.extend_apply _ _ k
  have valid (i : I) : GraphAt (ordLabel (b i).ord) c (X i) := by
    by_cases hi : ∃ k, f k = i
    · obtain ⟨k,rfl⟩ := hi
      rw [lookup]
      exact hU k
    rw [show X i = empty from Function.extend_apply' U _ i hi]
    refine ⟨le_iInf fun j : PEmpty => PEmpty.elim j,?_,?_⟩
    · intro x y
      simp only [mem_empty_read]
    · intro x
      rw [mem_empty_read,inf_bot_eq]
  obtain ⟨q,hq,j,g,hg⟩ := cover c X valid p hd hc
  refine ⟨q,hq,j,fun k => g (f k),?_⟩
  intro k
  have he := hg (f k)
  rw [lookup] at he
  exact he

#check EmbeddingAt.shrink
#check TupleCover.splice
#check TupleCover.pull
#print axioms EmbeddingAt.shrink
#print axioms TupleCover.splice
#print axioms TupleCover.pull
end MixedBV
end
