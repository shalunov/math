import IUGHChains

/-! Cardinality certificates for graph degree and bounded chain diameter.
A finite list of distinct witnesses gives a positive obstruction. In the
bounded-degree case a single cardinal bound works for all the balls of a
given radius. -/
namespace IUA11
open GH Set
variable {X : Type}

theorem small_iff (P : X → Prop) (n : ℕ) :
    (¬ Large (Fin (n+1)) P) ↔ {x | P x}.Finite ∧ {x | P x}.ncard ≤ n := by
  let S := {x | P x}
  constructor
  · intro h
    have fin : S.Finite := by
      by_contra hi
      let f := Set.Infinite.natEmbedding S hi
      exact h ⟨fun i => (f i.val).val,
        fun _ _ e => Fin.ext (f.injective (Subtype.ext e)), fun i => (f i.val).property⟩
    refine ⟨fin,?_⟩
    by_contra! hlt
    let := fin.fintype
    have le : Fintype.card (Fin (n+1)) ≤ Fintype.card S := by
      rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
      exact hlt
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
    exact h ⟨fun i => (f i).val,fun _ _ e => f.injective (Subtype.ext e),fun i => (f i).property⟩
  · rintro ⟨fin,le⟩ ⟨f,inj,hf⟩
    have b := (ncard_le_ncard (show range f ⊆ S by rintro _ ⟨i,rfl⟩; exact hf i) fin).trans le
    rw [ncard_range_of_injective inj,Nat.card_fin] at b
    omega

variable {G : SimpleGraph X} {r n : ℕ} {S : Set X}

/-- Grow the set of visited vertices along a chain. Each first visit
increases the allowed radius by r. A repeat needs no increase. -/
private theorem visits {x y : X} (p : F G r S x y) :
    ∃ W : Set X, W.Finite ∧ W ⊆ {z | F G r S x z} ∧ y ∈ W ∧
      ∀ z ∈ W, Near G (r * W.ncard) x z := by
  induction p with
  | start hx =>
    refine ⟨{x},finite_singleton x,singleton_subset_iff.mpr (F.start hx),mem_singleton x,?_⟩
    rintro _ rfl
    exact near_self _ _ _
  | @step y z p e hz ih =>
    obtain ⟨W,fin,sub,hy,b⟩ := ih
    by_cases h : z ∈ W
    · exact ⟨W,fin,sub,h,b⟩
    refine ⟨insert z W,fin.insert z,insert_subset (p.step e hz) sub,mem_insert _ _,?_⟩
    rw [ncard_insert_of_notMem h fin,Nat.mul_succ]
    rintro u (rfl|hu)
    · exact near_add (b y hy) e
    exact near_mono (b u hu) (Nat.le_add_right _ _)

theorem small_bound (h : ∀ x, ¬ Large (Fin (n+1)) (F G r S x)) :
    Bound G r S (r*n) := by
  intro x y p
  obtain ⟨W,_,sub,hy,b⟩ := visits p
  obtain ⟨fin,le⟩ := (small_iff _ n).mp (h x)
  exact near_mono (b y hy) (Nat.mul_le_mul_left r ((ncard_le_ncard sub fin).trans le))

private theorem union_bound {T : Set X} (ht : T.Finite) (B : X → Set X)
    (b : ∀ u, (B u).ncard ≤ n) : (⋃ u ∈ T, B u).ncard ≤ T.ncard * n := by
  induction T, ht using Set.Finite.induction_on with
  | empty => simp
  | @insert a T ha hf ih =>
    rw [biUnion_insert,ncard_insert_of_notMem ha hf,Nat.succ_mul,Nat.add_comm]
    exact (ncard_union_le _ _).trans (Nat.add_le_add (b a) ih)

variable [G.LocallyFinite] {D : ℕ}

private theorem ball_bound (hd : ∀ v, (G.neighborSet v).ncard ≤ D) (b : ℕ) :
    ∃ n : ℕ, ∀ x, {z | Near G b x z}.ncard ≤ n := by
  induction b with
  | zero => exact ⟨1,fun x => by simp [Near]⟩
  | succ b ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨D*n+1,?_⟩
    intro x
    have hf := Set.toFinite (G.neighborSet x)
    let B := fun v => {z | Near G b v z}
    have ht : (⋃ u ∈ G.neighborSet x, B u).Finite := hf.biUnion (fun u _ => ball_fin G b u)
    refine (ncard_le_ncard ?_ (ht.insert x)).trans ((ncard_insert_le _ _).trans
      (Nat.add_le_add_right ((union_bound hf B hn).trans (Nat.mul_le_mul_right n (hd x))) 1))
    intro z hz
    rcases near_succ.mp hz with rfl | ⟨v,e,h⟩
    · exact mem_insert _ _
    exact mem_insert_of_mem _ (mem_biUnion e h)

theorem bounds_small (hd : ∀ v, (G.neighborSet v).ncard ≤ D) (b : ℕ) :
    ∃ n : ℕ, ∀ (r : ℕ) (S : Set X), Bound G r S b →
      ∀ x, ¬ Large (Fin (n+1)) (F G r S x) := by
  obtain ⟨n,hn⟩ := ball_bound hd b
  refine ⟨n,?_⟩
  intro r S h x
  have sub : {y | F G r S x y} ⊆ {y | Near G b x y} := fun _ hy => h hy
  have fin := ball_fin G b x
  exact (small_iff _ _).mpr ⟨fin.subset sub,(ncard_le_ncard sub fin).trans (hn x)⟩

end IUA11
