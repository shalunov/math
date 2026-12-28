import TreeFilters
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

variable {Z : V.obj}

structure Setup (M : Presentation O) (H A U f a b π τ d r v X Y Z : V.obj)
    (l : List Formula) : Prop where
  collapse : Fragment.Collapse V H A U f l
  old : V.mem M.carrier A
  edges : V.mem M.edges A
  name : V.mem τ A
  coords : V.sub a A
  tests : Tests V M.carrier M.edges A
  closed : ClosedPrefixes V A
  read : Reader M A b π τ d r v
  masks : Masks V M.carrier M.edges a b π X Y Z

variable {forms : List Formula}

theorem Setup.check {M : Presentation O} (w : Setup M H A U f a b π τ d r v X Y Z forms)
    (g : Generic O G) (l : ∀ p ∈ G, ∀ q, Short V a p q → q ∈ G) :
    let I := Stream V b G
    let J := Shorter V π X Z I
    (Pass V π d r X Y I ↔ Hits V M.carrier M.edges A G) ∧
    (Pass V π d r X Y J ↔ LocalFilter V M.carrier M.edges A (Listed V A M.carrier a G)) ∧
    (Pass V π d r X Y J →
      ((Hits V M.carrier M.edges A G ↔ I = J) ∧
        (Hits V M.carrier M.edges A G → ∀ i, V.mem i V.omega →
          ((extension M g).mem (check M g i) (g.name τ) ↔ Scan V π v J i)))) := by
  intro I J
  have h := w.read
  have m := h.domain
  have t : J = Stream V b (Listed V A M.carrier a G) := shorter m h.full w.masks w.closed w.coords
  have eq : Pass V π d r X Y J ↔ LocalFilter V M.carrier M.edges A (Listed V A M.carrier a G) :=
    t.symm ▸ (pass_iff h w.masks (G := Listed V A M.carrier a G) (fun _ e => e.1))
  have u := true_test h w.masks w.old w.tests g
  refine ⟨u,eq,?_⟩
  intro p
  have z : Trace V A G ⊆ Listed V A M.carrier a G :=
    fun _ k => ⟨k.1,(M.valid _).mpr (g.valid _ k.2),l _ k.2⟩
  have j (k : Hits V M.carrier M.edges A G) : I = J := by
    have q := trace_unique (graph_order M) w.tests
      (trace_filter (graph_order M) w.tests w.old (to_meets M g) k) (eq.mp p) z
    rw [t,←q,stream_sub m]
  refine ⟨⟨j,fun e => u.mp (show Pass V π d r X Y I from e.symm ▸ p)⟩,?_⟩
  intro k
  rw [←j k]
  exact h.digit g ((h.test _).mpr k)

open Fragment

theorem setup (M : Presentation O) (a τ : V.obj) (c : Count V a) (l : List Formula)
    (params : List V.obj) :
    ∃ k χ H A U f b π d r v X Y Z, Universe V k χ H ∧
      Setup M H A U f a b π τ d r v X Y Z l ∧ ∀ x ∈ params, V.mem x A := by
  obtain ⟨T,u⟩ := Cross.digits M V.omega τ
  obtain ⟨f,g,J,s⟩ := schedule V M.carrier M.edges T
  obtain ⟨S,j,e⟩ := Bank13B2.count_union c s.2.2.1
  let L := M.carrier :: M.edges :: τ :: a :: params
  obtain ⟨k,χ,H,h,q,_⟩ := universe_above V (dataSet V S L)
  have sub := h.transitive _ q
  have p (x) (i : x ∈ L) := sub _ ((data_iff L).mpr (.inr (.inr i)))
  have base := (tuples h).both ((full V H h.transitive).both
    ((extensional h).both (elementary h l)))
  obtain ⟨_,m,d⟩ := base.both ((tests h (p M.carrier (by simp [L])) M.edges).both (prefixes h))
  obtain ⟨A,t,i,z,w⟩ := closure m sub (data_count L j)
  obtain ⟨⟨l₀,l₁,l₂,l₃⟩,t₀,t₁⟩ := d _ i w
  have hull : Hull V H A l := ⟨i,z,t _ ((data_iff _).mpr (.inr (.inl rfl))),l₀,l₁,l₂,l₃⟩
  have inc (x) (i : x ∈ L) := t _ ((data_iff L).mpr (.inr (.inr i)))
  have all : V.sub S A := fun _ r => t _ ((data_iff _).mpr (.inl r))
  obtain ⟨B,U,F,o⟩ := Fragment.graph V A
  have eq := o.total
  subst B
  obtain ⟨b,b₀,b₁⟩ := hull.roster
  obtain ⟨_,_,_,_,y⟩ := reader M u s (fun _ r => all _ ((e _).mpr (.inr r))) b₀ b₁
  obtain ⟨_,_,_,n⟩ := masks y.grid b₀ M.carrier M.edges a
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,⟨⟨hull,o⟩,inc _ (by simp [L]),inc _ (by simp [L]),
    inc _ (by simp [L]),fun _ r => all _ ((e _).mpr (.inl r)),t₀,t₁,y,n⟩,
    fun _ r => inc _ (by simp [L,r])⟩
end Reading

end IU13B2.Dyadic.InternalTree
