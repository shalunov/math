import RelayInternalMissingName
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

def deniedInNumbers (V : ZFCModel.{0}) (π : V.obj) (θ : SilverLanguage.Formula (Fin 2)) :=
  ∃ r D P L B c i j t, forcingDiagram V π r D P L B c ∧
    V.mem i D ∧ V.mem j D ∧ V.mem t V.omega ∧ Bit V π r j P ∧ Bit V π r j B ∧ Bit V π c i t ∧
    diagramSat V π r D (V.env i) (silverSentence (silverEvery θ)) ∧
    diagramSat V π r D (push L (push i (V.env j))) (refusal (silverReversed θ)) ∧
    ∀ a, V.mem a V.omega → ¬ diagramSat V π r V.omega (push a (V.env t)) (silverReversed θ)

theorem Diagram.read_value (b : Diagram V π Y d r) (h : V.isTrans U)
    (k : inColumn V d Y U D) (a : V.mem B V.omega) (t : valueTable V π r D B c)
    (u : V.mem i D) (v : V.mem j V.omega) (z : Bit V π c i j) :
    interpret V (V.app d B) (V.app d i) = V.app d j := by
  obtain ⟨g,m,o,f⟩ := b.value_map k t
  have q : Read.Evaluation V U (V.app d B) Y g := by
    refine ⟨h,m,?_⟩
    intro x n y
    obtain ⟨i,u,rfl⟩ := b.onto _ (k.1 _ n)
    have e := (k.2 _).mpr ⟨u,n⟩
    obtain ⟨j,v,w⟩ := t.total _ e
    rw [f _ _ e v w]
    constructor
    · intro z
      obtain ⟨p,g₀,rfl⟩ := b.onto _ (b.transitive _ (b.list.2 _ v).1 _ z)
      obtain ⟨l,s,live,l₀⟩ := (t.rule _ _ e v w _ g₀).mp ((b.bit _ _ g₀ v).mpr z)
      exact ⟨_,(b.live a u ((k.2 _).mp s).1).mp live,f _ _ s g₀ l₀⟩
    rintro ⟨z,l,rfl⟩
    have s := Read.stays h n l
    obtain ⟨q,p,rfl⟩ := b.onto _ (k.1 _ s)
    have y₀ := (k.2 _).mpr ⟨p,s⟩
    obtain ⟨z₀,v₀,v₁⟩ := t.total _ y₀
    rw [f _ _ y₀ v₀ v₁]
    exact (b.bit _ _ v₀ v).mp ((t.rule _ _ e v w _ v₀).mpr
      ⟨_,y₀,(b.live a u p).mpr l,v₁⟩)
  have l (x) (j : V.mem x U) : V.app g x = interpret V (V.app d B) x :=
    (interprets _ _ _).choose_spec _ _ _ q j
  exact (l _ ((k.2 _).mp u).2).symm.trans (f _ _ u v z)

theorem gap_code {θ : SilverLanguage.Formula (Fin 2)}
    (e : MarkedGap M θ l forms X A U f B Y G τ p α β₀ D s)
    (k : forcingPair V U Y (V.app f M.carrier) (V.app f M.edges) B)
    (grid : Grid V π) :
    deniedInNumbers V π θ := by
  have z := e.sample
  obtain ⟨d,r,b⟩ := make_diagram grid z.transitive z.small z.omega
  obtain ⟨D₀,P,L,B₀,c,h,q,x,y,w⟩ := k.write grid b
  have i₀ := (z.hull.c.maps.1.2 _ e.name).1
  have j₀ := (z.hull.c.maps.1.2 _ (z.elect.localF.inside _ e.start).1).1
  obtain ⟨i,m,m₀⟩ := b.onto _ (k.sub _ i₀)
  obtain ⟨j,n,n₀⟩ := b.onto _ (k.sub _ j₀)
  have v := (q.2 _).mpr ⟨m,by rwa [m₀]⟩
  have u := (q.2 _).mpr ⟨n,by rwa [n₀]⟩
  obtain ⟨t,a,g⟩ := h.values.total _ v
  have sub := (V.laws.power_spec _ _).mp h.column.1
  have bp := (b.bit _ _ n (sub _ h.carrier)).mpr (by rw [n₀,x]; exact e.gap.2.1)
  have bf := (b.bit _ _ n h.filter).mpr (by rw [n₀,w]; exact e.gap.1)
  refine ⟨r,D₀,P,L,B₀,c,i,j,t,h,v,u,a,bp,bf,g,?_,?_,?_⟩
  · apply (b.sat q _ _ (fun _ => m : ∀ i', V.mem (V.env i i') V.omega)).mpr
    exact (sectionHolds_iff _ _).mpr e.original
  · apply (b.sat q _ _ (slot_indices (sub _ h.order) m (fun _ => n :
      ∀ i', V.mem (V.env j i') V.omega))).mpr
    rw [compose_pair,y,m₀]
    have eq : V.app d ∘ (fun _ : Nat => j) = V.env (V.app f p) := funext fun _ => n₀
    rw [eq]
    exact e.gap.2.2.2.1
  intro a' a₀ v₀
  have truth := (b.sat b.all _ (push a' (V.env t)) (by rintro (_|_); exact a₀; exact a)).mp v₀
  obtain ⟨l',j'⟩ := e.gap.2.2.2.2.1
  have o := b.read_value k.ground q h.filter h.values v a g
  rw [m₀,w] at o
  exact j' ⟨_,(b.list.2 _ a₀).1⟩ ((sectionAt_iff θ ⟨_,l'⟩ ⟨_,(b.list.2 _ a₀).1⟩
    (V.app d ∘ push a' (V.env t)) rfl o.symm).mp truth)

end IU13B2.Dyadic.InternalTree.Loom
