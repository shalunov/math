import IU841Membership

open FirstOrder FirstOrder.Language IU822Internal IU822Internal.SyntaxZF
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

theorem tupleDef {n k : ℕ} (φ : L.Formula (Fin n ⊕ Fin k)) (p : Fin n → M) :
    Form.P (fun v : Fin k → M => φ.Realize (Sum.elim p v)) := by
  let f : (Fin n ⊕ Fin k) → ↥(Set.univ : Set M) ⊕ Fin k :=
    Sum.elim (fun i => .inl ⟨p i, Set.mem_univ _⟩) .inr
  have he : ∀ v : Fin k → M, Sum.elim Subtype.val v ∘ f = Sum.elim p v := by
    intro v
    funext i
    cases i <;> rfl
  have hv := formulaDef φ f
  simp only [he] at hv
  exact hv

theorem twoVec {M : Type u} (v : Fin 2 → M) : ![v 0,v 1] = v := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  obtain rfl := Subsingleton.elim j (0 : Fin 1)
  rfl

theorem oneVec {M : Type u} (v : Fin 1 → M) : (fun _ : Fin 1 => v 0) = v :=
  funext (fun i => congrArg v (Subsingleton.elim 0 i))

omit [Language.graph.Structure M] in
theorem replVec {n : ℕ} (v : Fin n → M) (a x y : M) :
    (Sum.elim (Sum.elim (Sum.elim v (fun _ : Unit => a))
      (fun _ : Unit => x)) (fun _ : Unit => y)) ∘
        Sum.elim (fun i => .inl (.inl (.inl i))) ![v1,v0] = Sum.elim v ![x,y] := by
  funext j
  cases j with
  | inl => rfl
  | inr j =>
    refine Fin.cases rfl (fun k => ?_) j
    obtain rfl := Subsingleton.elim k (0 : Fin 1)
    rfl

omit [Language.graph.Structure M] in
theorem outputVec {n : ℕ} (v : Fin n → M) (a b y x : M) :
    (Sum.elim (Sum.elim (Sum.elim (Sum.elim v (fun _ : Unit => a))
      (fun _ : Unit => b)) (fun _ : Unit => y)) (fun _ : Unit => x)) ∘
        Sum.elim (fun i => .inl (.inl (.inl (.inl i)))) ![v0,v1] = Sum.elim v ![x,y] := by
  funext j
  cases j with
  | inl => rfl
  | inr j =>
    refine Fin.cases rfl (fun k => ?_) j
    obtain rfl := Subsingleton.elim k (0 : Fin 1)
    rfl

set_option maxHeartbeats 800000 in
theorem zf822 (h : d.ZF) : M ⊨ zf := by
  constructor
  intro φ hp
  change IsAxiom φ at hp
  cases hp with
  | separation ψ =>
    rw [separationAx, close_iff]
    intro v
    simp only [every_iff,someOne_iff, Formula.realize_iff, Formula.realize_inf,
      atom_iff, memDef, Formula.realize_relabel]
    have hd : (Set.univ : Set M).Definable₁ Language.graph
        {x | ψ.Realize (Sum.elim v (fun _ => x))} := by
      change Form.P (fun t : Fin 1 → M => ψ.Realize (Sum.elim v (fun _ => t 0)))
      simp only [oneVec]
      exact tupleDef ψ v
    intro a
    obtain ⟨b,hb⟩ := h.separation _ hd a
    refine ⟨b,fun x => (hb x).trans (and_congr Iff.rfl ?_)⟩
    change ψ.Realize (Sum.elim v (fun _ => x)) ↔ _
    apply iff_of_eq
    apply congrArg (fun p => ψ.Realize p)
    funext i
    cases i <;> rfl
  | replacement ψ =>
    rw [replacementAx, close_iff]
    intro v
    simp only [every_iff,someOne_iff,Formula.realize_imp,uniqueOne_iff,
      Formula.realize_iff, Formula.realize_inf,atom_iff,memDef, Formula.realize_relabel,
      replVec,outputVec]
    have hd : (Set.univ : Set M).Definable₂ Language.graph
        {xy | ψ.Realize (Sum.elim v ![xy.1,xy.2])} := by
      change Form.P (fun t : Fin 2 → M => ψ.Realize (Sum.elim v ![t 0,t 1]))
      simp only [twoVec]
      exact tupleDef ψ v
    exact h.replacement _ hd
  | _ =>
      simp only [extensionalityAx,emptyAx,pairingAx,unionAx,powerAx,infinityAx,foundationAx,
        Sentence.Realize,every_iff,someOne_iff,Formula.realize_imp,Formula.realize_iff,
        Formula.realize_sup,Formula.realize_inf,Formula.realize_not,atom_iff,same_iff,memDef,
        v3,v2,v1,v0,Sum.elim_inl,Sum.elim_inr]
      first
      | exact h.ext
      | exact ⟨d.z,fun x hx => (h.empty x).mp hx⟩
      | exact h.pairing
      | exact h.union
      | exact h.power
      | exact h.foundation
      | exact ⟨d.w,⟨d.z,h.inductiveNat.1,fun x hx => (h.empty x).mp hx⟩,fun x hx => by
          obtain ⟨y,hy,h'⟩ := h.inductiveNat.2 x hx
          exact ⟨y,h',hy⟩⟩

end IU841.Link
