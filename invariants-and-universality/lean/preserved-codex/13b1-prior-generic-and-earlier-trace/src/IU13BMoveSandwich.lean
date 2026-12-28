import IU13BMoveLattice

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


include o m₀
theorem close_pair (h₀ : V.mem (V.ordered p (V.ordered s J)) C')
    (h₁ : V.mem (V.ordered q (V.ordered t K)) C')
    (d₀ : Pushes A₀ (V.ordered a (V.ordered u H)) (V.ordered p (V.ordered s J)))
    (d₁ : Pushes A₀ (V.ordered a (V.ordered u H)) (V.ordered q (V.ordered t K)))
    (st : V.sub s t) :
    ∃ z, V.mem z C' ∧ Pushes A₀ (V.ordered a (V.ordered u H)) z ∧
      V.atPair E z (V.ordered p (V.ordered s J)) ∧ V.atPair E z (V.ordered q (V.ordered t K)) := by
  obtain ⟨i,_,_,w,y,h⟩ := (m₀.points _).mp h₀
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) h
  obtain ⟨j,_,_,w₁,y₁,h⟩ := (m₀.points _).mp h₁
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) h
  obtain ⟨pa,e₀⟩ := open_step d₀
  obtain ⟨qa,e₁⟩ := open_step d₁
  have va := ((triple_iff _ _ _ _).mp d₀.1).1
  have c₀ := fun k : Clash V p q => k.blocks va pa qa
  have l := o.roster.union_mem w w₁ c₀
  obtain ⟨v,r₁,r₂⟩ := graph_union (o.roster.ok w) (o.roster.ok w₁) c₀
  obtain ⟨l₁,l₀⟩ := expanded j i v r₂.2.2 r₁.2.2
    (below_of_compare r₁.2.2 (pull_comparison pa va i e₀ e₁ st))
  have jt := components o.ops.transitive ((o.labels _).mp y₁).1
  have kt := components o.ops.transitive ((o.labels _).mp y).1
  have z := (m₀.points _).mpr ⟨l₁.1,_,_,l,(o.labels _).mpr
    ⟨o.ops.ordered jt.1 (o.roster.model.merge jt.2 kt.2),(triple_simple.mp l₁.1).2.1⟩,rfl⟩
  exact ⟨_,z,⟨d₀.1,l₀.1,(step_simple _ _ _ _ _).mpr
    ⟨fun _ m => ((union_iff _ _ _ _).mp m).elim (pa _) (qa _),
    (edge_pair _ _ _ _ _ _ _ _).mpr (merge_comparison e₀ e₁ st)⟩⟩,
    (m₀.edge _ _).mpr ⟨z,h₀,l₀.2.2⟩,(m₀.edge _ _).mpr ⟨z,h₁,l₁.2.2⟩⟩

end IU13B1.Motion
