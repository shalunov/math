import IU13BPriorBoth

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

def Fit (M : Presentation Ω) (N : Presentation Ω') (g : Generic Ω' G)
    (A W β i : V.obj) (Z : Set V.obj) :=
  ∀ p, V.mem p M.carrier → V.mem p A → early V p i →
    (p ∈ Rows N g M.carrier A W β ↔ p ∈ Z)

include co in
theorem paired_sound (A W β i : V.obj) :
    let j := compose (checkInclusion M z) l
    Sound N₁ (j.j M.carrier) (j.j A) (j.j W) (e.j (g.name β)) (l.j (filterObj M z)) (j.j i) ↔
      Fit M B₀ g A W β i Z := by
  intro j
  have iff' (p) : N₁.mem (j.j p) (l.j (filterObj M z)) ↔ p ∈ Z :=
    (l.mem _ _).trans (see (e := checkInclusion M z) (I₀ := filterObj M z) (filter_mem M z) p)
  have pass (p) : Causal.Pass N₁ (j.j W) (e.j (g.name β)) (j.j p) ↔
      Causal.Pass (extension B₀ g) ((checkInclusion B₀ g).j W) (g.name β) ((checkInclusion B₀ g).j p) := by
    refine (pass_iff j).trans (Iff.trans ?_ (pass_iff (checkInclusion B₀ g)).symm)
    exact forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ =>
      imp_congr_right fun _ => by
        exact (show N₁.atPair _ (j.j x) (j.j y) ↔ _ from
          (iff_of_eq (congrArg₂ (N₁.atPair (e.j (g.name β))) (co x).symm (co y).symm)).trans (e.graph _ _ _))
  constructor
  · intro s p m u b'
    have h := s _ ((j.mem _ _).mpr m) ((j.mem _ _).mpr u) ((early_iff j).mpr b')
    rw [pass,iff'] at h
    exact ⟨fun v => h.mp v.2.2,fun v => ⟨u,m,h.mpr v⟩⟩
  intro v x m u b'
  obtain ⟨p,k,rfl⟩ := (j.members _ _).mp m
  have a := (j.mem _ _).mp u
  have t := v p k a ((early_iff j).mp b')
  rw [pass,iff']
  exact ⟨fun q => t.mp ⟨a,k,q⟩,fun q => (t.mpr q).2.2⟩

end IU13B1.Prior
