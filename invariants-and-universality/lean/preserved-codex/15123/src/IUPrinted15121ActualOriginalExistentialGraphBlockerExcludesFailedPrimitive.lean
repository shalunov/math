import IUPrinted15121ActualFinitePrimitiveResidualObstructionFromSameAlgebra

open Set

namespace InvariantsUniversality.ResidualDetector.ActualPrimitiveMatrix

universe u v
noncomputable section

variable {σ : Signature.{v}} {A G : Type u} [AlgebraOf σ A] [AlgebraOf σ G]
variable {n m : ℕ} (φ : ActualPrimitiveMatrix σ n m)

/-- A finite existential graph diagram in the original language,
remembering precisely the parameter links and at most one unequal
pair. It will become a finite existential blocker sentence scheme. -/
structure GraphBlocker (σ : Signature.{v}) (n : ℕ) where
  Vars : Type u
  Premises : Type (max u v)
  [finiteVars : Finite Vars]
  [finitePremises : Finite Premises]
  atom : Premises → ActualGraphAtom σ Vars
  link : Fin n → Vars
  separates : Option (Vars × Vars)

attribute [instance] GraphBlocker.finiteVars GraphBlocker.finitePremises

def GraphBlocker.At {H : Type u} [AlgebraOf σ H] (k : GraphBlocker.{u,v} σ n)
    (a : Fin n → H) (x : k.Vars → H) : Prop :=
  (∀ j, x (k.link j) = a j) ∧
  (∀ q, x ((k.atom q).output) = AlgebraOf.eval (k.atom q).op (x ∘ (k.atom q).input)) ∧
    match k.separates with
    | none => True
    | some p => x p.1 ≠ x p.2

def GraphBlocker.Realizes {H : Type u} [AlgebraOf σ H] (k : GraphBlocker.{u,v} σ n)
    (a : Fin n → H) : Prop :=
  ∃ x : k.Vars → H, k.At a x

private def pairOfRole (r : φ.Role G) : Option (G × G) :=
  match r with
  | .separate x y _ => some (x,y)
  | _ => none

private def marked (a : Fin n → G) (s : Finset (ActualDiagramClause σ G))
    (r : Option (G × G)) : Finset G := by
  classical
  exact (Finset.univ.image a ∪
    s.biUnion (fun q => insert (AlgebraOf.eval q.1 q.2) (Finset.univ.image q.2))) ∪
      r.elim ∅ (fun p => {p.1,p.2})

private def markedParameter {a : Fin n → G} {s : Finset (ActualDiagramClause σ G)}
    {r : Option (G × G)} (i : Fin n) : marked a s r := by
  classical
  exact ⟨a i,Finset.mem_union.2 (Or.inl (Finset.mem_union.2
    (Or.inl (Finset.mem_image_of_mem a (Finset.mem_univ i)))))⟩

private def markedInput {a : Fin n → G} {s : Finset (ActualDiagramClause σ G)}
    {r : Option (G × G)} (q : s) (i : Fin (σ.arity q.val.1)) : marked a s r := by
  classical
  exact ⟨q.val.2 i,Finset.mem_union.2 (Or.inl (Finset.mem_union.2
    (Or.inr (Finset.mem_biUnion.2 ⟨q.val,q.property,Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem q.val.2 (Finset.mem_univ i))⟩))))⟩

private def markedOutput {a : Fin n → G} {s : Finset (ActualDiagramClause σ G)}
    {r : Option (G × G)} (q : s) : marked a s r := by
  classical
  exact ⟨AlgebraOf.eval q.val.1 q.val.2,Finset.mem_union.2 (Or.inl (Finset.mem_union.2
    (Or.inr (Finset.mem_biUnion.2 ⟨q.val,q.property,Finset.mem_insert_self _ _⟩))))⟩

private def markedPair {a : Fin n → G} {s : Finset (ActualDiagramClause σ G)}
    (x y : G) : (marked a s (some (x,y))) × (marked a s (some (x,y))) := by
  classical
  exact ⟨⟨x,Finset.mem_union.2 (Or.inr (Finset.mem_insert_self _ _))⟩,
    ⟨y,Finset.mem_union.2 (Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩⟩

private def compiled (a : Fin n → G) (s : Finset (ActualDiagramClause σ G))
    (r : Option (G × G)) : GraphBlocker.{u,v} σ n where
  Vars := marked a s r
  Premises := s
  finiteVars := inferInstance
  finitePremises := inferInstance
  atom q := ⟨q.val.1,markedInput q,markedOutput q⟩
  link := markedParameter
  separates := match r with
    | none => none
    | some (x,y) => some (markedPair x y)

private theorem compiled_realized (a : Fin n → G) (s : Finset (ActualDiagramClause σ G))
    (r : φ.Role G) : (compiled a s (φ.pairOfRole r)).Realizes a := by
  refine ⟨Subtype.val,fun _ => rfl,fun _ => rfl,?_⟩
  cases r with
  | nonempty => trivial
  | separate x y h => exact h
  | negative q h => trivial

private def extend {a : Fin n → G} {s : Finset (ActualDiagramClause σ G)}
    {r : Option (G × G)} [Nonempty A] (p : (compiled a s r).Vars → A) (g : G) : A := by
  classical
  exact if h : g ∈ marked a s r then p ⟨g,h⟩ else Classical.choice ‹Nonempty A›

private theorem extend_at {a : Fin n → G} {s : Finset (ActualDiagramClause σ G)}
    {r : Option (G × G)} [Nonempty A] (p : (compiled a s r).Vars → A) (g : marked a s r) :
    extend p g.val = p g := by
  classical
  exact dite_eq_left g.property

/-- The failed primitive extension gives a real existential blocker
true at the original tuple in G. It excludes the very same primitive
request at every tuple in every residual model. -/
theorem actual_existential_graph_blocker_of_failed_extension [Finite A] [Nonempty A]
    (a : Fin n → G) (h : ¬ φ.CanRealizeInResidualExtension (A := A) a) :
    ∃ k : GraphBlocker.{u,v} σ n, k.Realizes a ∧
      ∀ (H : Type u) [AlgebraOf σ H], IsResidualOf σ A H → ∀ (v' : Fin n → H),
        k.Realizes v' → ¬ ∃ b : Fin m → H, φ.realizesAt v' b := by
  classical
  obtain ⟨r,s,hs⟩ := φ.actual_finite_primitive_extension_obstruction a h
  let k := compiled a s (φ.pairOfRole r)
  refine ⟨k,φ.compiled_realized a s r,?_⟩
  intro H _ hH v'
  rintro ⟨u',hlink,hgraph,hsep⟩ ⟨b,hφ⟩
  have hExt : φ.CanRealizeInResidualExtension (A := A) v' :=
    ⟨H,inferInstance,hH,⟨id,fun _ _ => rfl⟩,b,Function.injective_id,hφ⟩
  have hRole := (φ.actual_roster_iff_named_roles v').1 ((φ.can_realize_iff_actual_witness_roster v').1 hExt)
  let lift (f : Hom σ H A) : G → A := extend (f.toFun ∘ u')
  have hLiftGraph (f : Hom σ H A) (q : ActualDiagramClause σ G) (hq : q ∈ s) :
      SatisfiesActualDiagramClause q (lift f) := by
    let j : s := ⟨q,hq⟩
    change lift f (AlgebraOf.eval q.1 q.2) = AlgebraOf.eval q.1 (lift f ∘ q.2)
    have hout : lift f (AlgebraOf.eval q.1 q.2) = f.toFun (u' (markedOutput j)) :=
      extend_at (f.toFun ∘ u') (markedOutput j)
    have hin : lift f ∘ q.2 = fun i => f.toFun (u' (markedInput j i)) :=
      funext (fun i => extend_at (f.toFun ∘ u') (markedInput j i))
    rw [hout,hin]
    exact (congrArg f.toFun (hgraph j)).trans (f.preserves q.1 (u' ∘ markedInput j))
  have hLinks (f : Hom σ H A) : lift f ∘ a = f.toFun ∘ v' := by
    funext i
    exact (extend_at (f.toFun ∘ u') (markedParameter i)).trans (congrArg f.toFun (hlink i))
  cases r with
  | nonempty =>
    obtain ⟨f,t,hp,_⟩ := hRole Role.nonempty
    exact hs (lift f) t (hLiftGraph f) ⟨(hLinks f).symm ▸ hp,trivial⟩
  | separate x y hxy =>
    let p := markedPair (a := a) (s := s) x y
    have hp : u' p.1 ≠ u' p.2 := hsep
    obtain ⟨f,t,hp',hn⟩ := hRole (Role.separate (u' p.1) (u' p.2) hp)
    have hx : lift f x = f.toFun (u' p.1) := extend_at (f.toFun ∘ u') p.1
    have hy : lift f y = f.toFun (u' p.2) := extend_at (f.toFun ∘ u') p.2
    exact hs (lift f) t (hLiftGraph f) ⟨(hLinks f).symm ▸ hp',
      fun e => hn (hx.symm.trans (e.trans hy))⟩
  | negative q hq =>
    obtain ⟨f,t,hp,hn⟩ := hRole (Role.negative q hq)
    exact hs (lift f) t (hLiftGraph f) ⟨(hLinks f).symm ▸ hp,(hLinks f).symm ▸ hn⟩

end
end InvariantsUniversality.ResidualDetector.ActualPrimitiveMatrix

#print axioms InvariantsUniversality.ResidualDetector.ActualPrimitiveMatrix.actual_existential_graph_blocker_of_failed_extension
