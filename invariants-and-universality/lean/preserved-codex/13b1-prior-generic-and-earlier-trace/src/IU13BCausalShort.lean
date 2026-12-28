import IU13BCausalImage

namespace IU13B1.Causal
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
variable {δ : Rule}
variable {o : V.obj}
variable {β : V.obj}
variable (w₀ : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)

def Rows (N : Presentation Ω) (g : Generic Ω G) (P A W β : V.obj) : Set V.obj :=
  let e := checkInclusion N g
  {q | V.mem q A ∧ V.mem q P ∧ Pass (extension N g) (e.j W) (g.name β) (e.j q)}

structure Translation (M : Presentation Ω) (N : Presentation Ω')
    (d A U f b π v W j K β μ R S D T σ : V.obj) : Prop where
  space : V.Product d A K
  votes : Named N M.carrier W f j d K β
  accepted : Selected N M.carrier W U f β μ
  realName : CopyName N A f b π v μ R S D T σ

include w₀ in
theorem translate (N : Presentation Ω') (o : V.Ordinal d) :
    ∃ K β μ R S D T σ, Translation M N d A U f b π v W j K β μ R S D T σ := by
  obtain ⟨K,m⟩ := V.cartesian d A
  obtain ⟨β,h⟩ := name_chart N o m M.carrier W f j
  obtain ⟨μ,y⟩ := select_name N M.carrier W U f β
  obtain ⟨_,_,_,_,_,c⟩ := copy_name N w₀.main.collapse.maps.1 w₀.main.collapse.hull.count b π v μ
  exact ⟨_,_,_,_,_,_,_,_,m,h,y,c⟩

variable (tr : Translation M B₀ d A U f b π v W j K β μ R S D T σ)

include w₀ tr in
theorem rows (g : Generic Ω' G) :
    Pull V A S G = Rows B₀ g M.carrier A W β := by
  rw [tr.realName.cones.canonical g]
  ext q
  refine (tr.realName.inputs g _).trans ?_
  exact and_congr_right fun i =>
    chosen tr.accepted w₀.main.collapse.maps.1 w₀.main.collapse.injective g i

include w₀ tr in
theorem digits (g : Generic Ω' G) :
    real (extension B₀ g) (g.name σ) ∧ ∀ n, V.mem n V.omega →
      (g.mem (check B₀ g n) (g.name σ) ↔ Scan V π v (Stream V b (Rows B₀ g M.carrier A W β)) n) := by
  rw [←rows w₀ tr g]
  exact ⟨(tr.realName.word g).1,fun n u => ((tr.realName.word g).2 n u).trans
    (table_read w₀.main.read.domain tr.realName.tape (to_meets B₀ g).inside u)⟩

end IU13B1.Causal
