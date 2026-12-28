import IU13BHDecSeparation

namespace IU13B1.HullDecisions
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

open IU13B1.PairedCuts
variable {B₁ D₀ g₁ h : V.obj}

variable (it : Iteration V P L T D₀) (cj : Cut V P j R)
    (hi : V.mem i V.omegaTwo) (hj : V.mem j V.omegaTwo)
    (sub : V.sub i j) (ci : Cut V P i Q)
    (cl : Reading.ClosedPrefixes V A)
    (nw : V.Map w V.omega A) (ont : V.Onto w V.omega A)
    (ja : V.mem j A) (de : DenseOn V P L D)

include it cj nw ont in
theorem least_offer (m : V.mem x R) (a₀ : V.mem r A)
    (h : BelowOffer V L j d D x r) :
    ∃ y s, V.mem y R ∧ V.atPair L y x ∧ FirstAt V R L j w d D y s := by
  obtain ⟨n,mem,eq⟩ := ont _ a₀
  obtain ⟨B,b⟩ := V.cut V.omega (push w (push R (push L (push x (push j (push d (V.env D)))))))
    (fun e => ∃ s y, V.atPair (e 1) (e 0) s ∧ V.mem y (e 2) ∧ V.atPair (e 3) y (e 4) ∧
      BelowOffer V (e 3) (e 5) (e 6) (e 7) y s)
    (by unfold BelowOffer Rise.Fits Bank13B2.Prefix; int16410)
  have ord := cut_order it.orderOn cj
  have wr : V.atPair w n r := eq ▸ (nw.2 _ mem).2
  obtain ⟨k,hk,minimal⟩ := V.laws.foundation _
    (nonempty_set ((b _).mpr ⟨mem,r,x,wr,m,ord.refl _ m,h⟩))
  obtain ⟨kn,s,y,l,t,r₀,z⟩ := (b _).mp hk
  refine ⟨y,s,t,r₀,k,kn,l,z,?_⟩
  intro i i₀ v u y' n₀ p' f
  exact minimal _ i₀ ((b _).mpr ⟨V.omega_ord.1 _ kn _ i₀,v,y',u,n₀,
    ord.transitive _ _ _ n₀ t m p' r₀,f⟩)

include it cj hj cl ja de in
theorem separates (y₀ : V.mem y R)
    (w₀ : V.atPair w i p)
    (first : ∀ k, V.mem k n → ∀ s, V.atPair w k s →
      ∀ u, V.mem u R → V.atPair L u y → ¬BelowOffer V L j d D u s)
    (p₀ : V.mem p A) (sel : BelowOffer V L j d D x p)
    (l : V.mem i n) : SplitBy V P L A j x y := by
  obtain ⟨u,pr,xu⟩ := sel.2.2
  have up := (it.projections.restrict _ hj _ _ (de.1 _ sel.1) pr).1
  have ur := (cj _).mpr ⟨up,prefix_early pr⟩
  refine ⟨u,up,cl _ _ _ p₀ ja pr,prefix_early pr,xu,?_⟩
  intro bad
  obtain ⟨z,b,c,g⟩ := restrict_common it (ord_mem V.laws.omegaTwo_spec.1.1 hj) cj y₀ ur bad
  exact first _ l _ w₀ _ b c ⟨sel.1,sel.2.1,u,pr,g⟩

end IU13B1.HullDecisions
