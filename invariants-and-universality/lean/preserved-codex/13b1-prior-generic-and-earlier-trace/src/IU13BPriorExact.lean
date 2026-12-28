import IU13BPriorSound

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


variable (w₀ : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (shape : ∀ x, V.mem x M.carrier → V.mem x A → Hulls.Packet V A d x)
variable {j₀ : V.obj}
variable (nat₀ : Native M d A W f K j₀ β)
  (g : Generic Ω G) (vd : Verdict M g a) (cp : Captured M g A f d)

include w₀ shape nat₀ vd cp in
theorem whole (o : V.Ordinal d) :
    Rows M g M.carrier A W β = Reading.Trace V A G := by
  let E := extension M g
  let e := checkInclusion M g
  obtain ⟨Y,c⟩ := disagreement M g d A W β
  have eq (i) : E.mem (e.j i) Y ↔ V.mem i d ∧ ¬ Agrees M g A W β i :=
    (c _).trans (and_congr (e.mem _ _) (not_congr (sound_iff M g)))
  have before (i) (id : V.mem i d) : Agrees M g A W β i := by
    by_contra ng
    obtain ⟨x,hx,least⟩ := E.laws.foundation _ (nonempty_set ((eq _).mpr ⟨id,ng⟩))
    obtain ⟨k,ik,rfl⟩ := (e.members _ _).mp ((c _).mp hx).1
    apply ((eq _).mp hx).2
    apply advances w₀ shape nat₀ g vd cp
    intro j jk
    by_contra no
    exact least _ ((e.mem _ _).mpr jk) ((eq _).mpr ⟨o.1 _ ik _ jk,no⟩)
  have l := advances w₀ shape nat₀ g vd cp before
  have bound (p) (mp : V.mem p M.carrier) (ma : V.mem p A) : early V p d := by
    rintro i ⟨v,y⟩
    exact ((shape _ mp ma).location _ _ y).1
  ext p
  constructor
  · intro hp
    exact ⟨hp.1,(l p hp.2.1 hp.1 (bound _ hp.2.1 hp.1)).mp hp⟩
  rintro ⟨ma,hp⟩
  have mp := (M.valid _).mpr (g.valid _ hp)
  exact (l p mp ma (bound _ mp ma)).mpr hp

end IU13B1.Prior
