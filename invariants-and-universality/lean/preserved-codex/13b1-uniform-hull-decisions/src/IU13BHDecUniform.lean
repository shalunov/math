import IU13BHDecTraces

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

variable (sys : System V P L T D φ ψ) (ct : Cut V P t J)
    (ht : V.mem t V.omegaTwo) (lim : NoLast V t)
    (rd : Rise.Ready V P L A)

include sys ct ht lim rd in
theorem uniform (v : V.Onto w V.omega A)
    (tr : Trail V P L A t w f b h B)
    (gu : Guards V P L f b h)
    (sep : ∀ n, V.mem n V.omega → Distinguishes V P L A (V.app f n) (V.app h n))
    (u : Threaded V f b q)
    (agree : ∀ i, V.mem i V.omega → Bank13B2.Prefix V q (V.app f i) (V.app b i)) :
    UniformAt (cut_order sys.iter.orderOn ct) A t q := by
  have o := ord_mem V.laws.omegaTwo_spec.1.1 ht
  have sub := V.laws.omegaTwo_spec.1.1.1 _ ht
  obtain ⟨_,_,dom,c,_,_,_,lifts,_⟩ := rd
  intro X i dense
  obtain ⟨Y,ya,e,k⟩ := demand_at sys.iter (.inl ht) ct lifts i dense
  obtain ⟨n,m,h₀⟩ := v _ ya
  have req := (tr.step _ m).2.2.2.2
  rw [h₀] at req
  have s₀ := V.laws.infinity.1.2 _ m
  obtain ⟨j₀,_,Q,ci,_,f'⟩ := tr.tile _ s₀
  have pass := Rise.preserve sys o sub c lim v dom tr gu ct u s₀
  refine ⟨_,j₀,?_⟩
  intro G g mg
  obtain ⟨x,d,a,xg⟩ := selected sys.iter ct ht j₀ ci f' pass g (agree _ s₀) mg
  obtain ⟨_,_,m₀,m₁,_⟩ := f'.1 _ _ a
  obtain ⟨p,px,pa,dp⟩ := k _ (req e x d a) m₁
  refine ⟨_,px,pa,?_⟩
  intro Z z mz same
  obtain ⟨y,r,b',yz⟩ := selected sys.iter ct ht j₀ ci f' pass z (agree _ s₀) mz
  have h : d = r := by
    by_contra ne
    rcases sep _ s₀ _ _ _ _ a b' ne with left|right
    · exact excludes_other sys.iter ct ht j₀ g z xg yz same left
    exact excludes_other sys.iter ct ht j₀ z g yz xg (fun v m l f => (same v m l f).symm) right
  subst r
  obtain ⟨s,ms,sq,sy⟩ := z.directed _ mz _ yz
  obtain ⟨m₂,m₃⟩ := (ct _).mp (dense.1 _ px)
  obtain ⟨p',pp,sp⟩ := fits_weaken sys.iter o m₀ m₂ dp ((ct _).mp (z.valid _ ms)).1
    (pass y d b' s (z.valid _ ms) sq.2.2 sy.2.2)
  obtain rfl := eq_pre pp (earlier_prefix sys.iter m₂ m₃)
  exact z.weaker _ ms _ ⟨z.valid _ ms,dense.1 _ px,sp⟩

end IU13B1.HullDecisions
