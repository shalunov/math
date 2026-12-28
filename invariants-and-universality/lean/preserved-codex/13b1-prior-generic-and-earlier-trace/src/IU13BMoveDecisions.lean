import IU13BMoveFusion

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


structure Desk (A₀ : Stock V) (T X P Q S : V.obj) : Prop where
  roster : FirstTrace.Roster V T X P
  ops : Operations V T
  cuts : Cuts V T
  labels : Portion V T A₀.Q Q
  pairs : V.mem Q T
  stems : ValidStems A₀ S
  bank : V.mem S T
  schedule : ∃ w, V.mem w T ∧ V.Map w V.omega S ∧ V.Onto w V.omega S

variable (o : Desk A₀ T X P Q S)
include o
theorem Desk.decide (n₀ : V.mem N T) (g : FilterOver V T P F) :
    ∃ a, V.mem a F ∧ ∀ s, V.mem s S → InternalTree.Resolved V P Q N s a := by
  obtain ⟨L,h,j⟩ := o.cuts.allRows o.roster.order o.pairs n₀ o.bank
  suffices u : DenseIn V P L by
    obtain ⟨a,l,r⟩ := g.meets _ h u
    exact ⟨_,l,((j _).mp r).2⟩
  refine ⟨fun _ m => ((j _).mp m).1,?_⟩
  intro p hp
  obtain ⟨w,iw,mw,z⟩ := o.schedule
  obtain ⟨K,v,k,u,m,a₀,e⟩ := progress o.ops o.roster o.cuts o.pairs n₀ iw mw hp
  obtain ⟨f,i,l,b,e₁⟩ := project o.cuts o.roster.order mw k u m a₀ e
  obtain ⟨a,c,r⟩ := rows_close o.cuts o.roster i l (fun _ q => (e₁ _ q).1)
  refine ⟨a,(j _).mpr ⟨c,?_⟩,b ▸ r _ V.laws.infinity.1.1⟩
  intro s is₀
  obtain ⟨n,d,rfl⟩ := z _ is₀
  exact InternalTree.strengthen (e₁ _ d).2 (r _ (V.laws.infinity.1.2 _ d))

def Register (V : ZFCModel.{0}) (P Q S D a B : V.obj) :=
  V.sub B Q ∧ (∀ q, V.mem q B → ∃ t, V.mem t P ∧ V.atPair D t q ∧ V.sub t a) ∧
  ∀ s, V.mem s S → ∀ J, V.mem (V.ordered s J) Q → ∀ t, V.mem t P →
    V.atPair D t (V.ordered s J) → ¬Clash V a t → ∃ K, V.mem (V.ordered s K) B

theorem Desk.mark (d : V.mem D T) (g : FilterOver V T P F) :
    ∃ a B, V.mem a F ∧ V.mem B T ∧ Register V P Q S D a B := by
  obtain ⟨N,n,eq⟩ := o.cuts.flip o.roster.order o.pairs d
  obtain ⟨a,b,r⟩ := o.decide n g
  obtain ⟨B,h,e⟩ := o.cuts.heads o.roster.order o.pairs n ((o.roster.entries _).mp (g.sub _ b)).1
  refine ⟨a,B,b,h,fun _ m => ((e _).mp m).1,?_,?_⟩
  · intro q m
    obtain ⟨j,t,i,k,v⟩ := (e _).mp m
    exact ⟨_,i,(eq.2 _ _ j i).mp k,v⟩
  intro s u J j t i k v
  obtain ⟨_,l,⟨K,rfl⟩,w⟩ := (r _ u).resolve_right
    (fun y => v (y _ j ⟨J,rfl⟩ _ i ((eq.2 _ _ j i).mpr k)))
  exact ⟨_,(e _).mpr ⟨l,w⟩⟩

end IU13B1.Motion
