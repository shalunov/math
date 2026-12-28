import IU13BPairRemaster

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


variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable (ordr : OrderOn V P L) (other : OrderOn V P' L')

variable {α ι : V.obj} {Y₀ : Set V.obj}

theorem rebase (p₁ : Bank13B2.Prefix V q k b) (p₂ : Bank13B2.Prefix V r k b)
    (le : V.sub (V.app j i) k)
    (h : JoinedAt ordr other A W f j d K A₁ t f₁ ι α q i Z G) :
    JoinedAt ordr other A W f j d K A₁ t f₁ ι α r i Z G := by
  obtain ⟨Q,Q',ct,ct',ξ,η,w,v,z',g,pre,front,back⟩ := h
  refine ⟨Q,Q',ct,ct',ξ,η,w,v,z',g,?_,front,back⟩
  intro x pr
  exact pre x ((Bank13B2.shorten p₁ le).mp ((Bank13B2.shorten p₂ le).mpr pr))

theorem exchange_later [Countable V.obj] (pr : Projections V P' L') (hk : V.mem k V.omegaTwo)
    (p₁ : Bank13B2.Prefix V q k b) (p₂ : Bank13B2.Prefix V r k b)
    (g : Generic (internalOrder other) G) (qg : q ∈ G) (mr : V.mem r P') :
    ∃ Y, Generic (internalOrder other) Y ∧ r ∈ Y ∧
      (∀ x, early V x k → (x ∈ Y ↔ x ∈ G)) ∧
      ∀ i, V.sub (V.app j i) k →
        JoinedAt ordr other A W f j d K A₁ t f₁ ι α q i Z G →
        JoinedAt ordr other A W f j d K A₁ t f₁ ι α r i Z Y := by
  have u := pr.restrict _ hk _ _ (g.valid _ qg) p₁
  have bg := g.weaker _ qg _ ⟨g.valid _ qg,u.1,u.2.1⟩
  obtain ⟨Y,y,h,l⟩ := retain other pr hk mr p₂ g bg
  refine ⟨Y,y,h,l,?_⟩
  intro i le pair
  exact keep_pair ordr other (rebase ordr other p₁ p₂ le pair)
    (fun _ _ => Iff.rfl) (fun _ m => (l _ (early_mono le m)).symm)

theorem root_exchange [Countable V.obj] (pr : Projections V P' L') (hk : V.mem k V.omegaTwo)
    (p₁ : Bank13B2.Prefix V q k b) (p₂ : Bank13B2.Prefix V r k b)
    (e : V.app j (V.succ a) = k) (mr : V.mem r P')
    (h : RootPair ordr other A W f j d K A₁ t f₁ ι α q a Z) :
    RootPair ordr other A W f j d K A₁ t f₁ ι α r a Z := by
  obtain ⟨G,g,qg,pair⟩ := h
  obtain ⟨Y,y,l,_,ok⟩ := exchange_later (A := A) (W := W) (f := f) (j := j) (d := d)
    (K := K) (A₁ := A₁) (t := t) (f₁ := f₁) (ι := ι) (α := α) (Z := Z)
    ordr other pr hk p₁ p₂ g qg mr
  exact ⟨Y,y,l,ok _ (by rw [e]; exact refl _) pair⟩

end IU13B1.PairedCuts
