import IU13BMoveLocal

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


theorem progress (o : Operations V T) (R₀ : FirstTrace.Roster V T X P)
    (d : Cuts V T) (q₀ : V.mem Q T) (n₀ : V.mem N T)
    (h : V.mem w T) (m₀ : V.Map w V.omega S) (hp : V.mem p P) :
    ∃ K v, V.Product V.omega P K ∧ V.mem v T ∧ V.Map v V.omega K ∧
      V.app v V.empty = V.ordered V.empty p ∧
      ∀ i, V.mem i V.omega → Advance V P Q N w (V.app v i) (V.app v (V.succ i)) := by
  obtain ⟨K,y,l⟩ := o.product o.omega R₀.order
  obtain ⟨J,j,e⟩ := d.moves R₀.order q₀ n₀ h y
  have one (s a : V.obj) (ha : V.mem a P) :
      ∃ b, V.mem b P ∧ V.sub a b ∧ InternalTree.Resolved V P Q N s b := by
    by_cases u : ∀ q, V.mem q Q → StemAt V s q → ∀ t, V.mem t P →
        V.atPair N q t → Clash V a t
    · exact ⟨_,ha,fun _ v => v,.inr u⟩
    push Not at u
    obtain ⟨q,b₁,k,t,t₀,j₁,g⟩ := u
    obtain ⟨_,e₁,e₂⟩ := graph_union (R₀.ok ha) (R₀.ok t₀) g
    exact ⟨_,R₀.union_mem ha t₀ g,e₁.2.2,.inl ⟨_,b₁,k,t,t₀,j₁,e₂.2.2⟩⟩
  obtain ⟨f,z,m,c⟩ := o.choice y j (by
    intro i hi
    obtain ⟨n,a,hn,ha,rfl⟩ := (l _).mp hi
    obtain ⟨b,hb,ab,r⟩ := one (V.app w n) a ha
    have g := (product_entry l _ _).mpr ⟨V.laws.infinity.1.2 _ hn,hb⟩
    exact ⟨_,g,(e.2 _ _ hi g).mpr ⟨_,a,b,_,rfl,rfl,(m₀.2 _ hn).2,ab,r⟩⟩)
  obtain ⟨v,a,b,r⟩ := o.iterate y z m
    ((product_entry l _ _).mpr ⟨V.laws.infinity.1.1,hp⟩)
  refine ⟨_,_,l,a,b,map_at b r.1,?_⟩
  intro i hi
  rw [V.run_eval m b r _ hi]
  exact (e.2 _ _ (b.2 _ hi).1 (m.2 _ (b.2 _ hi).1).1).mp (c _ (b.2 _ hi).1)

end IU13B1.Motion
