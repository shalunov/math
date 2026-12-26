import IU1643Chain

namespace InvariantsUniversality.FixedMoving.Iteration
open Cardinal Order InvariantsUniversality.MissingColors
noncomputable section
open scoped Classical

variable {D : Book} {X Y : Type}

theorem thin (D : Book) (U : Set P) :
    ∃ S : Set P, S.Countable ∧ S ⊆ U ∧ ∀ p ∈ U, ∃ q ∈ S, Compatible D p q := by
  let A : Set (Set P) := {S | S ⊆ U ∧ S.Pairwise fun p q => ¬ Compatible D p q}
  have h (C : Set (Set P)) (sub : C ⊆ A)
      (chain : IsChain (· ⊆ ·) C) (_ : C.Nonempty) :
      ∃ B ∈ A, ∀ s ∈ C, s ⊆ B := by
    refine ⟨⋃₀ C, ⟨Set.sUnion_subset fun t ht => (sub ht).1, ?_⟩,fun _ ht =>
      Set.subset_sUnion_of_mem ht⟩
    intro p hp q hq ne
    obtain ⟨s,hs,a⟩ := Set.mem_sUnion.mp hp
    obtain ⟨t,ht,b⟩ := Set.mem_sUnion.mp hq
    obtain ⟨u,hu,x,y⟩ := chain.directedOn s hs t ht
    exact (sub hu).2 (x a) (y b) ne
  obtain ⟨S,_,hS,hm⟩ := zorn_subset_nonempty A h ∅ ⟨Set.empty_subset _,by simp⟩
  refine ⟨S,ccc D S hS.2,hS.1,?_⟩
  intro p hp
  by_contra! no
  have ins : insert p S ∈ A := by
    refine ⟨Set.insert_subset hp hS.1,?_⟩
    intro a ha b hb ne
    rcases ha with rfl|ha <;> rcases hb with rfl|hb
    · exact False.elim (ne rfl)
    · exact no _ hb
    · rintro ⟨r,x,y⟩
      exact no _ ha ⟨r,y,x⟩
    · exact hS.2 ha hb ne
  exact no p (hm ins (Set.subset_insert ..) (Set.mem_insert ..)) ⟨p,refl ..,refl ..⟩

/-- Uniform countable table of decisions at each argument. -/
theorem nice {f : X → P → Y → Prop} (hf : Total D f) (x : X) :
    ∃ S : Set (P × Y), S.Countable ∧
      (∀ p, ∃ q y, Ext D ⊤ q p ∧ ∃ r, (r,y) ∈ S ∧ Ext D ⊤ q r) ∧
      (∀ p y, (p,y) ∈ S → f x p y) := by
  obtain ⟨T,hT,sub,pre⟩ := thin D {p | ∃ y, f x p y}
  have ch (p : T) : ∃ y, f x p.val y := sub p.property
  choose g hg using ch
  have : Countable T := hT.to_subtype
  refine ⟨Set.range (fun p : T => (p.val,g p)),Set.countable_range _,?_,?_⟩
  · intro p
    obtain ⟨s,y,hs,hy⟩ := hf.1 p x
    obtain ⟨t,ht,r,a,b⟩ := pre s ⟨y,hy⟩
    exact ⟨r,g ⟨t,ht⟩,trans a hs,t,⟨⟨t,ht⟩,rfl⟩,b⟩
  · rintro p y ⟨t,e⟩
    cases e
    exact hg t

theorem nice_function {f : X → P → ℕ → Prop} (hf : Total D f) :
    ∃ N : X → Line, (∀ x p, ∃ q y, Ext D ⊤ q p ∧
        ∃ r, (r,y) ∈ (N x).val ∧ Ext D ⊤ q r) ∧
      (∀ x p y, (p,y) ∈ (N x).val → f x p y) := by
  choose s hs e h using nice hf
  exact ⟨fun x => ⟨s x,hs x⟩,e,h⟩

theorem nice_real {f : ℕ → P → ℕ → Prop} (hf : Total D f) :
    ∃ N : Name, Valid (Ext D ⊤) N ∧
      ∀ n p m, Read (Ext D ⊤) N n p m → f n p m := by
  obtain ⟨N,hN,e⟩ := nice_function hf
  have sub (n p m) (h : Read (Ext D ⊤) N n p m) : f n p m := by
    obtain ⟨s,a,b⟩ := h
    exact hf.2.2 _ _ _ _ (e _ _ _ a) b
  exact ⟨N,⟨fun p n => hN n p,fun n p m l a b =>
    hf.2.1 _ _ _ _ (sub _ _ _ a) (sub _ _ _ b)⟩,sub⟩

theorem countable_range {f : X → P → Y → Prop} (hf : Total D f) (x : X) :
    {y | ∃ p, f x p y}.Countable := by
  obtain ⟨S,hS,d,e⟩ := nice hf x
  apply (hS.image Prod.snd).mono
  rintro y ⟨p,hp⟩
  obtain ⟨q,z,a,r,b,c⟩ := d p
  have he := hf.2.1 x q z y (hf.2.2 _ _ _ _ (e _ _ b) c) (hf.2.2 _ _ _ _ hp a)
  exact ⟨(r,z),b,he⟩

/-- No name for a function from a smaller infinite cardinal onto a
larger ground cardinal can be forced surjective, even below one condition. -/
theorem preserves {f : X → P → Y → Prop} (hf : Total D f)
    (hi : ℵ₀ ≤ #X) (hlt : #X < #Y) : ∃ y, ∀ x p, ¬ f x p y := by
  let R (x : X) : Set Y := {y | ∃ p, f x p y}
  have hc : (⨆ x, #(R x)) ≤ ℵ₀ :=
    ciSup_le' fun x => Cardinal.mk_le_aleph0_iff.mpr (countable_range hf x).to_subtype
  have card := (mk_iUnion_le R).trans (mul_le_mul' le_rfl hc)
  rw [mul_eq_max hi le_rfl,max_eq_left hi] at card
  by_contra! cover
  have e : (⋃ x, R x) = Set.univ := Set.eq_univ_of_forall fun y => by
    obtain ⟨x,p,hp⟩ := cover y
    exact Set.mem_iUnion.mpr ⟨x,p,hp⟩
  rw [e,mk_univ] at card
  exact hlt.not_ge card

end
end InvariantsUniversality.FixedMoving.Iteration
