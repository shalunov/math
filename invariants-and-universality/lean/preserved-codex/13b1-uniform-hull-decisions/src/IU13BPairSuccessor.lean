import IU13BPairEarlier

namespace IU13B1.PairedCuts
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

open IU13B1.Prior

open IU13B1.Gap


theorem successor (sys : System V P L T D φ ψ)
    (hi : V.mem i V.omegaTwo) (hj : V.mem j V.omegaTwo) (ij : V.sub i j)
    (first : Advance V P L A i j) (last : Reaches V P L A j (V.succ j)) :
    Advance V P L A i (V.succ j) := by
  intro Q S l h b F mb fr prep
  obtain ⟨R,r⟩ := cut_exists V P j
  obtain ⟨q,mq,pq,tq,p₀⟩ := first Q R l r b F mb fr prep
  have o := ord_mem V.laws.omegaTwo_spec.1.1 hj
  obtain ⟨B,g,v⟩ := Rise.shift sys.iter hi l r o ij fr mq.1 pq tq
  obtain ⟨p,mp,lq,t₀⟩ := last R S r h q B mq g
  refine ⟨p,mp,(Bank13B2.shorten lq ij).mp pq,?_,prepared_step o p₀ lq⟩
  intro x d e z mz zp zx
  obtain ⟨y,py⟩ := prefix_exists V z j
  have z₀ := ((h _).mp mz).1
  have my := (r _).mpr ⟨prefix_condition sys.iter z₀ o py,prefix_early py⟩
  have yq := restrict_edge sys.iter o ((h _).mp mp.1).1 z₀ zp py lq
  obtain ⟨_,zy,down,_⟩ := sys.iter.projections.restrict _ hj _ _ z₀ py
  have ⟨x₀,e₀⟩ := (r _).mp (cut_inside l r ij _ (fr.1 _ _ e).1)
  exact t₀ y d (v _ _ my ⟨yq,x,e,down _ x₀ e₀ zx⟩) z mz zp zy

end IU13B1.PairedCuts
