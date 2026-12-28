import IU13BMoveJoin

namespace IU13B1.Motion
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

variable {A₀ : Stock V} {w m h i c e C' a' p' q' : V.obj} {yes : Bool} {θ : Formula}

variable (o : Desk A₀ T X P Q S)
variable (m₀ : Frame A₀ P Q C' E)


theorem encounter (d : DenseOn V C' E D) (m₁ : Frame A₀ P Q C' E)
    (r₀ : Register V P Q S D a B) (z : ¬Cross.Failure A₀ a B)
    (i : RowAt A₀ r s J) (j : V.sub a r) :
    ∃ w v, V.mem w D ∧ Pushes A₀ v (V.ordered r (V.ordered s J)) ∧ Pushes A₀ v w := by
  obtain ⟨h,u,y⟩ := (triple_iff _ _ _ _).mp i
  obtain ⟨L,g,x,_⟩ := FixLabels.restricted (FixLabels.fixes h y)
  have l : Cross.Packet A₀ a s J L :=
    ⟨u,g,fun k b _ p₁ => h.2.1 _ _ _ (x _ (g.2 k b).2) (j _ p₁)⟩
  by_contra k
  apply z
  refine ⟨s,J,L,l,?_⟩
  intro t K e₀ f₀
  obtain ⟨p,_,b₀,p₀⟩ := r₀.2.1 _ e₀
  have v := ((m₁.points _).mp (d.1 _ b₀)).1
  rcases f₀ with c₁|c₁
  · exact k ⟨_,_,b₀,expanded i v h (refl _) (down p₀ j) (below_of_compare j c₁)⟩
  exact k ⟨_,_,b₀,(expanded v i h (down p₀ j) (refl _) (below_of_compare x c₁)).symm⟩

include o m₀
theorem old_dense (g : Generic (tripleOrder A₀) G) (z : FilterOver V T P F)
    (k : V.ordered (V.sUnion F) b ∈ G) (d : V.mem D T) (e₀ : DenseOn V C' E D) :
    ∃ x ∈ G, V.mem x D := by
  obtain ⟨a,B,i,_,r₀,x⟩ := coherence o m₀ d e₀ z
  obtain ⟨M₁⟩ := triple_presentation A₀
  obtain ⟨U,u₀⟩ := V.cut M₁.carrier (push M₁.edges (V.env D))
    (fun e => ∃ t, V.mem t (e 2) ∧ V.atPair (e 1) (e 0) t) (by int16410)
  obtain ⟨q,y,j|j⟩ := g.ground U
  · obtain ⟨_,t,m,n₀⟩ := (u₀ _).mp j
    exact ⟨_,g.weaker _ y _ ((M₁.edge _ _).mp n₀),m⟩
  obtain ⟨u,hu,v,w₀⟩ := g.directed _ k _ y
  obtain ⟨r,s,J,h,t,l,rfl⟩ := split_triple A₀ (g.valid _ hu)
  have a₀ : V.sub a r := fun _ m =>
    ((step_simple _ _ _ _ _).mp v.2.2).1 _ ((V.laws.union_spec _ _).mpr ⟨_,i,m⟩)
  obtain ⟨c,σ,m,n₀,p₀⟩ := encounter e₀ m₀ r₀ x ((triple_iff _ _ _ _).mpr ⟨h,t,l⟩) a₀
  exact (j _ (n₀.trans w₀) ((u₀ _).mpr ⟨(M₁.valid _).mpr n₀.1,c,m,(M₁.edge _ _).mpr p₀⟩)).elim

end IU13B1.Motion
