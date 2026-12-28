import TreeInitial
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

theorem unfold_branch (t : Trie V T E Y L) (h : Branch V T E b) :
    ∃ f, Branch V Y L f := by
  obtain ⟨_,r⟩ := V.relate V.omega Y (V.env b)
    (fun s => ∃ u, s 1 = V.ordered (s 0) u ∧ V.sub u (s 2)) (by int16410)
  change V.Rel V.omega Y _ (fun i y => ∃ u, y = V.ordered i u ∧ V.sub u b) at r
  obtain ⟨f,m,w⟩ := select r (by
    intro i a
    obtain ⟨_,k,l⟩ := truncation h a
    exact ⟨_,(path_iff t).mpr k,_,rfl,l⟩)
  refine ⟨f,m,?_⟩
  intro i a
  have d := V.laws.infinity.1.2 _ a
  obtain ⟨u,p,k⟩ := w _ a
  obtain ⟨v,q,l⟩ := w _ d
  have u₀ := (m.2 _ a).1
  have v₀ := (m.2 _ d).1
  apply (t.edges.2 _ _ u₀ v₀).mpr
  rw [p] at u₀
  rw [q] at v₀
  exact ⟨_,_,_,_,p,q,rfl,part h.1 ((path_iff t).mp u₀).2.1 k
    ((path_iff t).mp v₀).2.1 l (fun _ v => inc_mem v)⟩

theorem edge_tip (t : Trie V T E Y L) (h : V.atPair L x y) (a : Tip V x u) (b : Tip V y v) :
    V.atPair E u v := by
  obtain ⟨_,_,i,j,k⟩ := t.edges.1 _ h
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) k
  obtain ⟨n,f,_,g,rfl,rfl,rfl,s⟩ := (t.edges.2 _ _ i j).mp h
  obtain ⟨_,_,w,d⟩ := a
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) w
  obtain ⟨_,_,w,p⟩ := b
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) w
  obtain ⟨_,m,e⟩ := (path_iff t).mp j
  rw [← map_at m (s _ d),← map_at m p]
  exact e _ (end_mem V _)

theorem fold_branch (t : Trie V T E Y L) (h : Branch V Y L b) :
    ∃ f, Branch V T E f := by
  obtain ⟨_,r⟩ := V.relate V.omega T (V.env b)
    (fun s => ∃ y, V.atPair (s 2) (s 0) y ∧ Tip V y (s 1)) (by unfold Tip; int16410)
  change V.Rel V.omega T _ (fun i v => ∃ y, V.atPair b i y ∧ Tip V y v) at r
  obtain ⟨f,m,w⟩ := select r (by
    intro i a
    obtain ⟨j,e⟩ := h.1.2 _ a
    obtain ⟨n,u,k,_,g,_⟩ := (t.nodes _).mp j
    obtain ⟨x,y⟩ := g.2 _ (end_mem V n)
    exact ⟨_,x,_,e,n,u,k,y⟩)
  have d (i) (a : V.mem i V.omega) : Tip V (V.app b i) (V.app f i) := by
    obtain ⟨_,y,z⟩ := w _ a
    rwa [map_at h.1 y]
  exact ⟨_,m,fun _ a => edge_tip t (h.2 _ a) (d _ a) (d _ (V.laws.infinity.1.2 _ a))⟩

theorem branches (t : Trie V T E Y L) : (∃ f, Branch V T E f) ↔ ∃ b, Branch V Y L b :=
  ⟨fun ⟨_,b⟩ => unfold_branch t b,fun ⟨_,b⟩ => fold_branch t b⟩

end IU13B2.Dyadic.InternalTree
