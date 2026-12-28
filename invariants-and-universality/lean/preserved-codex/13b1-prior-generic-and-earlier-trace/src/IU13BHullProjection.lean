import IU13BHullNested

namespace IU13B1.Hulls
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


def Preimage (B₀ : Presentation Ω') (A f μ R : V.obj) :=
  ∀ {G}, ∀ g : Generic Ω' G, ∀ x, x ∈ Pull V A R G ↔ V.mem x A ∧
    g.mem (check B₀ g (V.app f x)) (g.name μ)

theorem preimage (B₀ : Presentation Ω') (m : V.Map f A U) (μ : V.obj) :
    ∃ R, Preimage B₀ A f μ R := by
  obtain ⟨Z,u⟩ := Cross.digits B₀ U μ
  obtain ⟨R,k⟩ := V.relate A B₀.carrier (push f (V.env Z))
    (fun e => ∃ y, V.atPair (e 2) (e 0) y ∧ V.atPair (e 3) y (e 1)) (by int16410)
  change V.Rel A B₀.carrier R (fun x p => ∃ y, V.atPair f x y ∧ V.atPair Z y p) at k
  refine ⟨R,?_⟩
  intro G g x
  apply and_congr_right
  intro i
  obtain ⟨j,b₀⟩ := m.2 _ i
  refine Iff.trans ?_ (Cross.digit_mem B₀ u g j).symm
  apply exists_congr
  intro p
  apply and_congr_right
  intro v
  rw [k.2 _ _ i ((B₀.valid _).mpr (g.valid _ v))]
  exact ⟨fun ⟨_,a,d⟩ => (map_at m a).symm ▸ d,fun d => ⟨_,b₀,d⟩⟩

structure CopyName (B₀ : Presentation Ω') (A f b π v μ R S D K σ : V.obj) : Prop where
  inputs : Preimage B₀ A f μ R
  cones : Normal V B₀.carrier B₀.edges A R S
  covers : Resolves V B₀.carrier B₀.edges A S D
  size : Count V D
  tape : Table V B₀.carrier b π v S K
  word : Spells B₀ K σ

theorem copy_name (B₀ : Presentation Ω') (m : V.Map f A U) (c : Count V A) (b π v μ : V.obj) :
    ∃ R S D K σ, CopyName B₀ A f b π v μ R S D K σ := by
  obtain ⟨R,r⟩ := preimage B₀ m μ
  obtain ⟨S,s⟩ := close_relation V B₀.carrier B₀.edges A R
  obtain ⟨D,d,k⟩ := register (graph_order B₀) c S
  obtain ⟨K,u⟩ := table V B₀.carrier b π v S
  obtain ⟨σ,z⟩ := spells B₀ K
  exact ⟨_,_,_,_,_,r,s,k,d,u,z⟩

end IU13B1.Hulls
