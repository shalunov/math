import IU13BPriorReport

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


variable {h : V.obj}

theorem internal_dense (o' : OrderOn V J L) (N : Presentation (internalOrder o'))
    (d' : DenseOn V N.carrier N.edges D) : DenseOn V J L D := by
  refine ⟨fun _ x => (N.valid _).mp (d'.1 _ x),?_⟩
  intro x i
  obtain ⟨y,l,z⟩ := d'.2 x ((N.valid _).mpr i)
  exact ⟨y,l,((N.edge _ _).mp z).2.2⟩

theorem actual_master (o' : OrderOn V J L) (N : Presentation (internalOrder o'))
    (k : Reading.Master V J L A q) : Reading.Master V N.carrier N.edges A q := by
  refine ⟨(N.valid _).mpr k.1,?_⟩
  intro D i d' x m v
  have l := internal_dense o' N d'
  obtain ⟨y,u,j,z,w,r,t⟩ := k.2 _ i l x ((N.valid _).mp m) ((N.edge _ _).mp v).2.2
  exact ⟨_,u,j,_,(N.valid _).mpr w,(N.edge _ _).mpr ⟨w,(N.valid _).mp m,r⟩,
    (N.edge _ _).mpr ⟨w,l.1 _ j,t⟩⟩

structure Dispatcher (M : Presentation Ω) (X R l b : V.obj) : Prop where
  list : V.Map l X (V.power M.carrier)
  dense : ∀ τ, V.mem τ X → DecidesAt V M.carrier M.edges M.carrier R τ (V.app l τ)
  witness : Supplies V M.carrier M.edges X M.carrier R b

theorem dispatch (M : Presentation Ω) (X R : V.obj) :
    ∃ l b, Dispatcher M X R l b := by
  obtain ⟨l,m,y⟩ := dense_list V M.carrier M.edges X M.carrier R
  obtain ⟨b,b'⟩ := supply_table V M.carrier M.edges X M.carrier R
  exact ⟨l,b,m,y,b'⟩

end IU13B1.Prior
