import TreeValued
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

open Fragment FirstTrace IU11121.Forcing IU11121.Extension
variable {forms : List Formula}

/-- Install a further finite family of operations before the schedule.
Checked labels, nice-name tables and atomic decisions are simultaneous. -/
theorem prepare_over (W : Stock V) (forms : List Formula) (params : List V.obj) (c : Count V S)
    (P : V.obj → V.obj → Prop)
    (extra_ops : ∀ {k χ H}, Universe V k χ H → V.mem (pres V).carrier H → V.mem W.Q H →
      V.mem V.omega H → V.mem (C V) H → Enough V H (P H)) :
    ∃ k χ H A U f, Universe V k χ H ∧ Prepared W H A U f forms ∧ Library W H A ∧ P H A ∧ V.sub S A ∧
      ∀ x ∈ params, V.mem x A := by
  obtain ⟨X,r⟩ := V.cartesian (C V) (C V)
  obtain ⟨B₁,j₀,j₁,j₂⟩ := labels V W.Q
  let L := j₀ :: X :: W.Q :: (C V) :: (pres V).carrier :: params
  let B := dataSet V S L
  obtain ⟨k,χ,H,h,b,_⟩ := universe_above V B
  have sub := h.transitive _ b
  have incl (x) (a : x ∈ L) : V.mem x B := (data_iff _).mpr (.inr (.inr a))
  have p := incl (pres V).carrier (by simp [L])
  have v := incl (C V) (by simp [L])
  have q := incl W.Q (by simp [L])
  have y := incl X (by simp [L])
  have naming := (criteria h (sub _ p)).both
    ((check_ops V H).both (compile W j₀ h (sub _ p) (sub _ q)))
  have etc := naming.both (extra_ops h (sub _ p) (sub _ q)
    (sub _ ((data_iff _).mpr (.inr (.inl rfl)))) (sub _ v))
  have extra := (acquire W h (sub _ p) (sub _ q)).both ((supports h (sub _ p)).both (joins h))
  have base := (tuples h).both ((full V H h.transitive).both
    ((extensional h).both (elementary h forms)))
  obtain ⟨_,m,d⟩ := base.both ((agrees h inclusionFormula).both
    ((requirements h (sub _ p)).both ((requests W H).both (extra.both etc))))
  obtain ⟨A,t,i,z,w⟩ := closure m sub (data_count L c)
  obtain ⟨⟨a,b,e,c'⟩,s,n,j,⟨k₀,l₀,u₀⟩,⟨atom,ch,cc⟩,ep⟩ := d _ i w
  have hull : Hull V H A forms := ⟨i,z,t _ ((data_iff _).mpr (.inr (.inl rfl))),a,b,e,c'⟩
  obtain ⟨Y,U,f,o⟩ := graph V A
  have eq := o.total
  subst Y
  have sl : Slice V H A U f forms := ⟨⟨hull,o⟩,h.transitive,s,n,t _ p,t _ v⟩
  refine ⟨_,_,_,_,_,_,h,⟨⟨sl,t _ q,fun _ _ => sl.packet_transfer
    (W := W) h (t _ q) r (sub _ y) j⟩,k₀,l₀,u₀⟩,⟨atom,ch,B₁,j₀,t _ (incl j₀ (by simp [L])),j₁,j₂,cc⟩,ep,?_,?_⟩
  · exact fun _ hx => t _ ((data_iff _).mpr (.inl hx))
  intro x hx
  exact t _ (incl x (by simp [L,hx]))



end IU13B2.Dyadic.InternalTree
