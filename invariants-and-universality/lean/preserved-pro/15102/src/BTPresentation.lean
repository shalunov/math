import BTLift
import UniformArrayCoreExact

/-! A presentation on actual ordinal slots. The index set of the original
presentation and its number of zero generators may both be arbitrarily large. -/
namespace Blocks
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups
universe u

theorem prepare_guest {k A : Type u} [Field k] [AddCommGroup A] [Module k A]
    {m : A →ₗ[k] A →ₗ[k] A} {lie : Bool} {T : Set (Term k × Term k)} {n : ℕ}
    {μ a : Cardinal.{u}} (hM : Member lie T n μ m) (hA : #A ≤ a)
    (hμ : ℵ₀ ≤ μ) (hma : μ ≤ a) :
    ∃ (Q : Type u) (_a : AddCommGroup Q) (_m : Module k Q) (q : Q →ₗ[k] Q →ₗ[k] Q)
      (π : A →ₗ[k] Q) (g : Slot a × Slot μ → A),
      Function.Surjective π ∧ (∀ x y, π (m x y) = q (π x) (π y)) ∧
      Ann m (LinearMap.ker π) ∧ (∀ v, word q n v = 0) ∧
      Width.AlgGenerates m g ∧ Width.BlockDeletes q (π ∘ g) Prod.fst := by
  classical
  obtain ⟨_, Q, aq, mq, q, π, onto, hom, ann, nil, J,B,g,b,gen,del,small⟩ := hM
  let I : Set B := {i | ∃ j, b j = i ∧ g j ≠ 0}
  let r : I → J := fun i => i.property.choose
  have hr (i : I) : b (r i) = i.val ∧ g (r i) ≠ 0 := i.property.choose_spec
  have inj : Function.Injective (fun i : I => g (r i)) := by
    intro i j he
    by_contra hne
    obtain ⟨d,_,kill,keep⟩ := del i.val
    have hji : b (r j) ≠ i.val := fun h => hne (Subtype.ext (h.symm.trans (hr j).1))
    have h' : d (g (r i)) = d (g (r j)) := congrArg d he
    rw [kill _ (hr i).1,keep _ hji] at h'
    exact (hr j).2 h'.symm
  let K := LinearMap.ker π
  have hI : #I ≤ a := (mk_le_of_injective inj).trans ((mk_le_of_surjective onto).trans hA)
  have hK : #K ≤ a := (mk_le_of_injective Subtype.val_injective).trans hA
  have total : #(I ⊕ K) ≤ a := by
    rw [mk_sum, lift_id, lift_id]
    exact (add_le_add hI hK).trans_eq (add_eq_self (hμ.trans hma))
  let E := toOrdinalSlots total
  let e : I ↪ Slot a := ⟨fun i => E (.inl i),fun _ _ h => Sum.inl.inj (E.injective h)⟩
  let s (i : I) : {j | b j = i.val} ↪ Slot μ := toOrdinalSlots (small i.val)
  let liftJ (j : J) := (onto (g j)).choose
  let row : I ⊕ K → Slot μ → A := Sum.elim
    (fun i => Function.extend (s i) (fun j => liftJ j.val) (fun _ => 0))
    (fun c t => if t = zeroSlot hμ then c.val else 0)
  let f : Slot a × Slot μ → A := fun p => Function.extend E row (fun _ _ => 0) p.1 p.2
  have read (i : I ⊕ K) (t : Slot μ) : f (E i,t) = row i t :=
    congrFun (E.injective.extend_apply row _ i) t
  have proj (i : I) (j : {j | b j = i.val}) :
      π (f (E (.inl i),s i j)) = g j.val := by
    rw [read]
    change π (Function.extend (s i) (fun j => liftJ j.val) (fun _ => 0) (s i j)) = _
    rw [(s i).injective.extend_apply]
    exact (onto _).choose_spec
  refine ⟨Q,aq,mq,q,π,f,onto,hom,ann,nil,?_,?_⟩
  · apply generates_of_lifts gen π hom
    · intro j hj
      let i : I := ⟨b j, j, rfl, hj⟩
      exact ⟨_,proj i ⟨j,rfl⟩⟩
    · intro x hx
      let c : K := ⟨x,hx⟩
      refine ⟨(E (.inr c), zeroSlot hμ),?_⟩
      rw [read]
      exact ite_eq_left rfl
  · apply deletes_of_rows del e
    rintro ⟨l,t⟩
    change π (f (l,t)) = 0 ∨ ∃ (i : I) (j : J), e i = l ∧ b j = i.val ∧ π (f (l,t)) = g j
    by_cases hl : l ∈ Set.range E
    · obtain ⟨i,rfl⟩ := hl
      cases i with
      | inl i =>
        by_cases ht : t ∈ Set.range (s i)
        · obtain ⟨j,rfl⟩ := ht
          exact Or.inr ⟨i,j.val,rfl,j.property,proj i j⟩
        · left
          have hz : f (E (.inl i),t) = 0 :=
            (read _ _).trans (Function.extend_apply' (f := s i) (fun j => liftJ j.val) (fun _ => 0) t ht)
          rw [hz,map_zero]
      | inr c =>
        left
        rw [read]
        change π (if t = zeroSlot hμ then c.val else 0) = 0
        split
        · exact c.property
        · exact map_zero _
    · left
      have hz : f (l,t) = 0 :=
        congrFun (Function.extend_apply' row (fun _ _ => 0) l hl) t
      rw [hz,map_zero]

end Blocks
