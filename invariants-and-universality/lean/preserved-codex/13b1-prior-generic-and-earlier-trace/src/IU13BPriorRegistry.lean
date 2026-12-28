import IU13BPriorNumbers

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


def Registry (V : ZFCModel.{0}) (H S f F : V.obj) :=
  ∀ x y z, V.mem x H → V.mem y H → V.mem z H →
    (V.mem z S ∨ V.atPair f (V.ordered x y) z) → ∃ n, V.mem n V.omega ∧ Sole V H F x y n z

theorem registry (r : Fragment.Rule V H f) (sm : Count V S) (sub : V.sub S H) (ne : V.mem a S) :
    ∃ F, Registry V H S f F := by
  obtain ⟨K,k⟩ := V.cartesian H H
  obtain ⟨l,T,m,b⟩ := number_all k r sm sub ne
  obtain ⟨B,t⟩ := V.cartesian K V.omega
  obtain ⟨F,d⟩ := V.relate B H (V.env l) (fun s =>
    ∃ i n j, s 0 = V.ordered i n ∧ V.atPair (s 2) i j ∧ V.atPair j n (s 1)) (by int16410)
  change V.Rel B H F (fun x z => ∃ i n j, x = V.ordered i n ∧ V.atPair l i j ∧ V.atPair j n z) at d
  refine ⟨F,?_⟩
  intro x y z hx hy hz ask
  have j := (product_entry k _ _).mpr ⟨hx,hy⟩
  obtain ⟨n,hn,q⟩ := (b _ j).1 z hz ask
  have e := (product_entry t _ _).mpr ⟨j,hn⟩
  refine ⟨n,hn,hz,⟨_,_,rfl,rfl,(d.2 _ _ e hz).mpr ⟨_,_,_,rfl,(m.2 _ j).2,q⟩⟩,?_⟩
  rintro w ⟨_,_,rfl,rfl,v⟩
  obtain ⟨i,p,i₀,p₀,h⟩ := d.1 _ v
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) h
  obtain ⟨a,c,k,l',k',w'⟩ := (d.2 _ _ i₀ p₀).mp v
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) l'
  rw [←map_at m k'] at w'
  exact (b _ j).2 _ _ _ w' q

end IU13B1.Prior
