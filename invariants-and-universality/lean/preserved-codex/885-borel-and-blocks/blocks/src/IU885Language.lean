import IU885ReceiverBorel
import IU822ZF

/-! Interpret the alternate pure membership syntax on the original
membership relation, including the two full parameter schemes. -/

namespace InvariantsUniversality.Internal884.Q885.Transfer
open ZF FirstOrder FirstOrder.Language IU822Internal.SyntaxZF
universe u
variable {M : Type u} [lang.Structure M]

def translator : IU822Internal.L →ᴸ lang where
  onFunction := fun {_} (f : Empty) => nomatch f
  onRelation := fun {n} r => by
    obtain ⟨rfl⟩ := r
    exact Relation.mem

scoped instance structure822 (M : Type u) [lang.Structure M] : IU822Internal.L.Structure M where
  funMap := fun f => nomatch f
  RelMap := fun {n} r x => by
    obtain ⟨rfl⟩ := r
    exact belongs (x 0) (x 1)

scoped instance expansion822 (M : Type u) [lang.Structure M] : translator.IsExpansionOn M where
  map_onFunction := fun f => nomatch f
  map_onRelation := by
    rintro n ⟨rfl⟩ x
    change Structure.RelMap (L:=lang) Relation.mem x = Structure.RelMap (L:=lang) Relation.mem ![x 0,x 1]
    congr 1
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    have e : j = 0 := Subsingleton.elim _ _
    subst j
    rfl

theorem mem822 (x y : M) : IU822Internal.mem x y ↔ x ∈ₘ y := Iff.rfl

theorem schema822 {α ι : Type} (φ : IU822Internal.L.Formula α) (r : α → M ⊕ ι) :
    FO (fun v : ι → M => φ.Realize (Sum.elim id v ∘ r)) := by
  refine ⟨(translator.onFormula φ).relabel r,fun v => ?_⟩
  rw [Formula.realize_relabel,translator.realize_onFormula]

variable [ZF M]

theorem sep822 {n : ℕ} (φ : IU822Internal.L.Formula (Fin n ⊕ Fin 1)) :
    M ⊨ separationAx φ := by
  rw [separationAx,close_iff]
  intro v
  apply (every_iff _ _).mpr
  intro a
  let r : Fin n ⊕ Fin 1 → M ⊕ Unit := Sum.elim (Sum.inl ∘ v) (fun _ => .inr ())
  obtain ⟨b,e⟩ := separation a (fun x => φ.Realize (Sum.elim id (fun _ => x) ∘ r)) (schema822 φ r)
  refine (someOne_iff _ _).mpr ⟨b,(every_iff _ _).mpr (fun x => ?_)⟩
  rw [Formula.realize_iff,Formula.realize_inf,atom_iff,atom_iff,Formula.realize_relabel]
  refine (e x).trans (and_congr_right fun _ => ?_)
  rw [iff_eq_eq]
  apply congrArg (fun w => φ.Realize w)
  funext i
  cases i <;> rfl

theorem repl822 {n : ℕ} (φ : IU822Internal.L.Formula (Fin n ⊕ Fin 2)) :
    M ⊨ replacementAx φ := by
  rw [replacementAx,close_iff]
  intro v
  apply (every_iff _ _).mpr
  intro a
  simp only [Formula.realize_imp,every_iff,uniqueOne_iff,Formula.realize_relabel,
    atom_iff,someOne_iff,Formula.realize_iff,Formula.realize_inf]
  intro h
  let r : Fin n ⊕ Fin 2 → M ⊕ Bool := Sum.elim (Sum.inl ∘ v) ![.inr false,.inr true]
  let f := fun x y : M => φ.Realize (Sum.elim id (fun b => if b then y else x) ∘ r)
  have d : FO (fun e : Bool → M => f (e false) (e true)) := by
    have l (e : Bool → M) : (fun b => if b then e true else e false) = e := by
      funext b
      cases b <;> rfl
    simp only [f,l]
    exact schema822 φ r
  have ex (x : M) (hx : x ∈ₘ a) : ∃! y, f x y := by
    refine (existsUnique_congr (fun y => ?_)).mp (h x hx)
    unfold f
    rw [iff_eq_eq]
    apply congrArg (fun w => φ.Realize w)
    funext i
    rcases i with i|j
    · rfl
    refine Fin.cases rfl (fun k => ?_) j
    have e : k = 0 := Subsingleton.elim _ _
    subst k
    rfl
  obtain ⟨b,e⟩ := replacement a f d ex
  refine ⟨b,fun y => (e y).trans (exists_congr fun x => and_congr_right fun _ => ?_)⟩
  unfold f
  rw [iff_eq_eq]
  apply congrArg (fun w => φ.Realize w)
  funext i
  rcases i with i|j
  · rfl
  refine Fin.cases rfl (fun k => ?_) j
  have w : k = 0 := Subsingleton.elim _ _
  subst k
  rfl

theorem zf822 (M : Type u) [lang.Structure M] [ZF M] : M ⊨ IU822Internal.zf := by
  constructor
  intro φ h
  change IsAxiom φ at h
  cases h with
  | separation f => exact sep822 f
  | replacement f => exact repl822 f
  | _ =>
    simp only [extensionalityAx,emptyAx,pairingAx,unionAx,powerAx,infinityAx,foundationAx,
      Sentence.Realize,every_iff,someOne_iff,Formula.realize_iff,Formula.realize_imp,
      Formula.realize_not,Formula.realize_inf,Formula.realize_sup,atom_iff,same_iff,v3,v2,v1,v0,
      Sum.elim_inl,Sum.elim_inr,mem822]
    first
    | exact fun _ _ => ZF.ext
    | exact ⟨∅ₘ,zero⟩
    | exact fun a b => ⟨pair a b,fun _ => pair_spec⟩
    | exact fun a => ⟨join a,fun _ => join_spec⟩
    | exact fun a => ⟨power a,fun _ => power_spec⟩
    | exact ⟨ωₘ,⟨∅ₘ,zero_nat,zero⟩,fun x h => ⟨_,next_nat h,mem_succ x⟩⟩
    | exact fun a ⟨x,m⟩ => foundation a (fun z => zero x (z ▸ m))

end InvariantsUniversality.Internal884.Q885.Transfer
