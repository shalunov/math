import TreeReader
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

open IU11121.Forcing IU11121.Extension Cross StemCode
namespace Reading
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}
variable {π τ ρ₀ δ₀ γ₀ : V.obj}

open Fragment

theorem dense_triples (Z : Presentation (tripleOrder W)) (k : DenseOn V Z.carrier Z.edges D₀) :
    DenseTriples W D₀ := by
  refine ⟨fun _ h => (Z.valid _).mp (k.1 _ h),?_⟩
  intro p h
  obtain ⟨q,m,t⟩ := k.2 _ ((Z.valid _).mpr h)
  exact ⟨_,m,(Z.edge _ _).mp t⟩

theorem accepted (Z : Presentation (tripleOrder W)) (m : Reader Z A b π τ d r t)
    (j : Direct W A a) (g : Generic (tripleOrder W) G) (l : a ∈ G) :
    Accept V π d r (Stream V b G) := by
  apply (m.test G).mpr
  intro D u k
  obtain ⟨x,v,w,y⟩ := j.meets g l _ u (dense_triples Z k)
  exact ⟨x,y,v,w⟩

structure Preparation (Z : Presentation (tripleOrder W)) (τ S A : V.obj) (forms : List Formula) : Prop where
  coverage : V.sub S A
  contains : V.mem τ A
  read : ∃ b π d r t, Reader Z A b π τ d r t ∧
    ∀ x, V.mem x A → Triple W x → ∃ y, Refines (tripleOrder W) y x ∧ Direct W A y ∧
      ∀ {G} (h : Generic (tripleOrder W) G), y ∈ G →
        x ∈ G ∧ Accept V π d r (Stream V b G) ∧
          ∀ i, V.mem i V.omega →
            ((extension Z h).mem (check Z h i) (h.name τ) ↔ Scan V π t (Stream V b G) i)
  small : ∃ k χ H U f, Universe V k χ H ∧ Collapse V H A U f (missing :: forms)

theorem pre_read (Z : Presentation (tripleOrder W)) (τ : V.obj) (forms : List Formula)
    (params : List V.obj) (c : Count V S) :
    ∃ A, Preparation Z τ S A forms ∧ ∀ x ∈ params, V.mem x A := by
  obtain ⟨T,u⟩ := Cross.digits Z V.omega τ
  obtain ⟨f,g,J,l⟩ := schedule V Z.carrier Z.edges T
  obtain ⟨Y,s,e⟩ := Bank13B2.count_union c l.2.2.1
  obtain ⟨_,_,_,_,_,_,_,A,_,_,_,_,_,hz,m,inc,p,_,_,_,act⟩ :=
    supplied W forms (τ :: Z.carrier :: Z.edges :: params) s
  have d := m.data.candidate.slice.d
  obtain ⟨b,j,o⟩ := d.hull.roster
  obtain ⟨_,_,_,_,r⟩ := reader Z u l (fun _ i => inc _ ((e _).mpr (.inr i))) j o
  refine ⟨A,⟨fun _ i => inc _ ((e _).mpr (.inl i)),p _ (by simp),
    ⟨_,_,_,_,_,r,?_⟩,_,_,_,_,_,hz,d⟩,fun x h => p x (by simp [h])⟩
  intro x hx t
  obtain ⟨p,q,K,v,_,_,rfl⟩ := split_triple W t
  obtain ⟨F,_,_,_,ws⟩ := act _ (d.unpack hx).1 v
  obtain ⟨b,w⟩ := ws.master _ t
  refine ⟨_,b,w,?_⟩
  intro G h k
  have a := accepted Z r w h k
  exact ⟨h.weaker _ k _ b,a,r.digit h a⟩
end Reading

end IU13B2.Dyadic.InternalTree
