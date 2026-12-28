import IU13BPriorMinimum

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


open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {h : V.obj} {env : Env V}
variable {α : Property}

variable (w₀ : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (tr : Translation M B₀ d A U f b π v W j K β μ R S D T σ)
variable (nxt : Next B₀ A U W D k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)
variable {yes : Bool} {p' h' x' y' : V.obj}

variable {N₁ : ZFCModel.{0}}
variable (z : Generic Ω Z) (g : Generic Ω' G)
variable (l : Inclusion (extension M z) N₁) (e : Inclusion (extension B₀ g) N₁)
variable (co : ∀ x, e.j ((checkInclusion B₀ g).j x) = (compose (checkInclusion M z) l).j x)

def Fault (M : Presentation Ω) (N : Presentation Ω') (z : Generic Ω Z) (g : Generic Ω' G)
    (A W β q i u : V.obj) :=
  let e := checkInclusion N g
  V.mem q M.carrier ∧ V.mem q A ∧ V.mem i W ∧ V.atPair q i u ∧
  Fit M N g A W β i Z ∧ Vote M z i u (q ∈ Z) ∧
  ¬((extension N g).atPair (g.name β) (e.j i) (e.j u) ↔ q ∈ Z)

include w₀ co in
theorem locate (od : V.Ordinal d)
    (shape : ∀ x, V.mem x M.carrier → V.mem x A → Hulls.Packet V A d x)
    (vd : Verdict M z a) (bad : ¬Fit M B₀ g A W β d Z) :
    ∃ q i u, Fault M B₀ z g A W β q i u := by
  let e' := checkInclusion B₀ g
  obtain ⟨m,_,b₀,prev⟩ := minimum z g l e co bad od
  by_contra none
  apply b₀
  intro q v' aq early'
  have k (i u) (wi : V.mem i W) (t : V.atPair q i u)
      (v : Vote M z i u (q ∈ Z)) :
      (extension B₀ g).atPair (g.name β) (e'.j i) (e'.j u) ↔ q ∈ Z :=
    Classical.byContradiction fun j => none ⟨q,i,u,v',aq,wi,t,prev _ (early' _ ⟨_,t⟩),v,j⟩
  obtain ⟨yes,no⟩ := vd q v'
  constructor
  · intro row
    by_contra n
    obtain ⟨i,u,t,ia,y⟩ := no n
    obtain ⟨id,h,_⟩ := (shape q v' aq).location _ _ t
    have wi := (w₀.spine.coords _).mpr ⟨h,id,ia⟩
    have vote' : Vote M z i u (q ∈ Z) := by rwa [show (q ∈ Z) = False from eq_false n]
    exact n ((k _ _ wi t vote').mp ((pass_iff e').mp row.2.2 i u wi t))
  intro n
  refine ⟨aq,v',(pass_iff e').mpr ?_⟩
  intro i u wi t
  apply (k _ _ wi t ?_).mpr n
  rw [show (q ∈ Z) = True from eq_true n]
  exact yes n _ _ t

end IU13B1.Prior
