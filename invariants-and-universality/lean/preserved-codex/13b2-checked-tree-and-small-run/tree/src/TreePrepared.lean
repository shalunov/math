import TreeSupplies
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open Fragment FirstTrace

def Joins (V : ZFCModel.{0}) (A : V.obj) :=
  ∀ a b, V.mem a A → V.mem b A → V.mem (V.sUnion (V.pair a b)) A

theorem joins (h : Universe V k χ H) : Enough V H (Joins V) := by
  obtain ⟨T,t⟩ := V.cartesian H H
  obtain ⟨_,r⟩ := V.relate T H (V.env H)
    (fun e => ∃ a b, e 0 = V.ordered a b ∧ ∀ x, V.mem x (e 1) ↔ V.mem x a ∨ V.mem x b)
    (by int16410)
  apply (collect t r).apply
  intro A s g a b m n
  obtain ⟨z,d,x,y,u,l⟩ := g _ _ m n
    ⟨_,small_union h (h.pair (s _ m) (s _ n)),a,b,rfl,union_iff V a b⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) u
  rwa [V.laws.ext (V.sUnion (V.pair a b)) z (fun i => (union_iff V a b i).trans (l i).symm)]

variable {forms : List Formula}
structure Prepared (W : Stock V) (H A U f : V.obj) (forms : List Formula) : Prop where
  candidate : Candidate W H A U f forms
  acquires : Acquires W A
  supports : Supports V A
  joins : Joins V A

/-- The same hull is prepared for every membership table in it. No
generic, realized antichain, or assumption of maximality enters here. -/
theorem prepare (W : Stock V) (forms : List Formula) (params : List V.obj) (c : Count V S) :
    ∃ k χ H A U f, Universe V k χ H ∧ Prepared W H A U f forms ∧ V.sub S A ∧
      ∀ x ∈ params, V.mem x A := by
  obtain ⟨X,r⟩ := V.cartesian (C V) (C V)
  let L := X :: W.Q :: (C V) :: (pres V).carrier :: params
  let B := dataSet V S L
  obtain ⟨k,χ,H,h,b,_⟩ := universe_above V B
  have sub := h.transitive _ b
  have incl (x) (a : x ∈ L) : V.mem x B := (data_iff _).mpr (.inr (.inr a))
  have p := incl (pres V).carrier (by simp [L])
  have v := incl (C V) (by simp [L])
  have q := incl W.Q (by simp [L])
  have y := incl X (by simp [L])
  have extra := (acquire W h (sub _ p) (sub _ q)).both ((supports h (sub _ p)).both (joins h))
  have base := (tuples h).both ((full V H h.transitive).both
    ((extensional h).both (elementary h forms)))
  obtain ⟨_,m,d⟩ := base.both ((agrees h inclusionFormula).both
    ((requirements h (sub _ p)).both ((requests W H).both extra)))
  obtain ⟨A,t,i,z,w⟩ := closure m sub (data_count L c)
  obtain ⟨⟨a,b,e,c'⟩,s,n,j,k₀,l₀,u₀⟩ := d _ i w
  have hull : Hull V H A forms := ⟨i,z,t _ ((data_iff _).mpr (.inr (.inl rfl))),a,b,e,c'⟩
  obtain ⟨Y,U,f,o⟩ := graph V A
  have eq := o.total
  subst Y
  have sl : Slice V H A U f forms := ⟨⟨hull,o⟩,h.transitive,s,n,t _ p,t _ v⟩
  refine ⟨_,_,_,_,_,_,h,⟨⟨sl,t _ q,fun _ _ => sl.packet_transfer
    (W := W) h (t _ q) r (sub _ y) j⟩,k₀,l₀,u₀⟩,?_,?_⟩
  · exact fun _ hx => t _ ((data_iff _).mpr (.inl hx))
  intro x hx
  exact t _ (incl x (by simp [L,hx]))

end IU13B2.Dyadic.InternalTree
