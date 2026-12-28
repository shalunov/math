import IU13BPriorExact

namespace IU13B1.Prior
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

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}


theorem run_from (sys : System V P L T D φ ψ) (ready : Rise.Ready V P L A)
    (ha : V.mem a V.omegaTwo) (aa : V.mem a A) (hd : V.mem d V.omegaTwo)
    (da : V.mem d A) (la : V.sub a d) (l : Cut V P a Q) (k : Cut V P d J)
    (m : Reading.Master V Q L A b) (pa : V.mem p A) (hp : V.mem p J)
    (pr : Bank13B2.Prefix V p a x) (bx : V.atPair L b x) :
    ∃ q, Reading.Master V J L A q ∧ Bank13B2.Prefix V q a b ∧ V.atPair L q p := by
  let F := V.singleton (V.ordered b p)
  have pair (y z) : V.atPair F y z ↔ y = b ∧ z = p := by
    constructor
    · intro h
      exact ordered_inj (M := V) (((V.laws.pair_spec _ _ _).mp h).elim id id)
    rintro ⟨rfl,rfl⟩
    exact (V.laws.pair_spec _ _ _).mpr (.inl rfl)
  have ob := cut_order sys.iter.orderOn l
  have front : Front V P Q L A a b F := by
    refine ⟨?_,?_,?_⟩
    · intro y z t'
      obtain ⟨rfl,rfl⟩ := (pair _ _).mp t'
      exact ⟨m.1,ob.refl _ m.1,((k _).mp hp).1,pa,x,pr,bx⟩
    · exact fun _ _ _ _ v w _ => ((pair _ _).mp v).2.trans ((pair _ _).mp w).2.symm
    intro y hy yb
    exact ⟨_,_,(pair _ _).mpr ⟨rfl,rfl⟩,_,hy,ob.refl _ hy,yb⟩
  obtain ⟨q,mq,pre,tr⟩ := spanning sys ready _ _ ha aa hd da la _ _ l k _ _ m front
  have q₀ := ((k _).mp mq.1).1
  have qb := (sys.iter.projections.restrict _ ha _ _ q₀ pre).2.1
  obtain ⟨y,j,t'⟩ := tr _ _ ((pair _ _).mpr ⟨rfl,rfl⟩) q mq.1 (sys.iter.orderOn.refl _ q₀) qb
  obtain ⟨u,w⟩ := (k _).mp hp
  obtain rfl := eq_pre j (earlier_prefix sys.iter u w)
  exact ⟨q,mq,pre,t'⟩

end IU13B1.Prior
