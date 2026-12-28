import IU13BSupportCaps

namespace IU13B1.Supports
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}


theorem decision (o : OrderOn V P L) (u : V.isTrans H)
    (c : Fragment.Collapse V H A U f (forms l₀)) (p' : V.mem P A)
    (pow : V.mem (V.power P) A) (w : Resolver V P L z) (m : V.mem z A)
    (g : Hits V P L A G) (hx : V.mem X A) :
    ∃ p ∈ G, V.mem p A ∧ (V.mem p X ∨ ∀ r, V.mem r P → V.atPair L r p → ¬V.mem r X) := by
  obtain ⟨Y,ay,py,eq⟩ := caps u c.hull p' pow hx
  have d := w.2 _ py
  obtain ⟨p,k,a,b⟩ := g _ (closed_value u c w.1 m ay py) (Reading.dense o d)
  obtain ⟨p₀,l|l⟩ := (d _).mp b
  · exact ⟨p,k,a,.inl ((eq p p₀).mp l)⟩
  exact ⟨p,k,a,.inr fun r hr t y => l r hr t ((eq r hr).mpr y)⟩

theorem reflects_edge (M : Presentation Ω) (c : Fragment.Collapse V H A U f l₀)
    (u : V.mem M.edges A) (l : V.atPair (V.app f M.edges) x y) :
    ∃ p q, V.mem p A ∧ V.mem q A ∧ V.app f p = x ∧ V.app f q = y ∧ Refines Ω p q := by
  have j := c.transitive _ (c.maps.1.2 _ u).1 _ l
  have pair' := c.transitive _ j _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  obtain ⟨r,ar,rfl⟩ := c.maps.2 _ (c.transitive _ pair' _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)))
  obtain ⟨s,bs,rfl⟩ := c.maps.2 _ (c.transitive _ pair' _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl)))
  exact ⟨_,_,ar,bs,rfl,rfl,(M.edge _ _).mp ((c.graph_entry u ar bs).mp l)⟩

theorem induced (M : Presentation Ω) (u : V.isTrans H)
    (c : Fragment.Collapse V H A U f (forms l₀))
    (p' : V.mem M.carrier A) (e : V.mem M.edges A)
    (pow : V.mem (V.power M.carrier) A) (w : Resolver V M.carrier M.edges z) (m : V.mem z A)
    (g : LocalFilter V M.carrier M.edges A (Reading.Trace V A G)) :
    Induced V U (V.app f M.carrier) (V.app f M.edges) (Collected V A f G) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro _ ⟨x,h,a,rfl⟩
    exact (c.reflects a p').mpr (g.inside _ ⟨a,h⟩).2
  · rintro _ ⟨x,h,a,rfl⟩ y r
    obtain ⟨p,q,ap,aq,eq,rfl,le⟩ := reflects_edge M c e r
    obtain rfl := c.injective _ _ ap a eq
    exact ⟨_,(g.weak _ ⟨a,h⟩ _ aq ((M.valid _).mpr le.2.1) ((M.edge _ _).mpr le)).2,aq,rfl⟩
  · rintro _ ⟨x,h,a,rfl⟩ _ ⟨y,i,b,rfl⟩
    obtain ⟨p,⟨ap,hp⟩,x',y'⟩ := g.directed _ ⟨a,h⟩ _ ⟨b,i⟩
    exact ⟨_,⟨p,hp,ap,rfl⟩,(c.graph_entry e ap a).mpr x',(c.graph_entry e ap b).mpr y'⟩
  intro X hX
  obtain ⟨Y,a,rfl⟩ := c.maps.2 X hX
  obtain ⟨p,⟨_,hp⟩,ap,l⟩ :=
    decision (graph_order M) u c p' pow w m g.meets a
  refine ⟨_,⟨p,hp,ap,rfl⟩,l.imp ((c.reflects ap a).mpr) ?_⟩
  intro n q hq
  obtain ⟨r,s,ar,as',rfl,eq,le⟩ := reflects_edge M c e hq
  obtain rfl := c.injective _ _ as' ap eq
  exact fun v => n _ ((M.valid _).mpr le.1) ((M.edge _ _).mpr le) ((c.reflects ar a).mp v)

end IU13B1.Supports
