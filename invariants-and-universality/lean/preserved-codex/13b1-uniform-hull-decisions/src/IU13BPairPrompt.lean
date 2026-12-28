import IU13BPairAllCuts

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

variable {g₁ h : V.obj}
variable (sys : System V P L T D φ ψ) (ct : Cut V P t J)
    (ht : V.mem t V.omegaTwo) (lim : NoLast V t)
    (rd : Rise.Ready V P L A)


include sys ct ht lim rd in
theorem earlier_prompt (v : V.Onto w V.omega A)
    (tr : Trail V P L A t w f b h B)
    (gu : Guards V P L f b h)
    (q₀ : V.mem q J) (u : Threaded V f b q)
    (agree : ∀ i, V.mem i V.omega → Bank13B2.Prefix V q (V.app f i) (V.app b i))
    (kt : V.mem k t) (ck : Cut V P k R)
    (xa : V.mem X A) (dense : DenseOn V R L X) :
    ∃ i, V.mem i t ∧ Prompt V J L A q X i := by
  have o := ord_mem V.laws.omegaTwo_spec.1.1 ht
  have sub := V.laws.omegaTwo_spec.1.1.1 _ ht
  obtain ⟨_,_,dom,c,_,_,_,lifts,_⟩ := rd
  obtain ⟨Y,ya,e,k₀⟩ := demand_at sys.iter (.inl (sub _ kt)) ck lifts xa dense
  obtain ⟨n,m,h₀⟩ := v _ ya
  have g := (tr.step _ m).2.2.2.2
  rw [h₀] at g
  have s₀ := V.laws.infinity.1.2 _ m
  obtain ⟨j₀,_,Q,ci,_,f'⟩ := tr.tile _ s₀
  have pass := Rise.preserve sys o sub c lim v dom tr gu ct u s₀
  refine ⟨_,j₀,?_⟩
  intro r mr l
  obtain ⟨x,d,y,z,yj,yr,yx,_⟩ := Rise.advance sys.iter (sub _ j₀) ci ct o (o.1 _ j₀)
    f' q₀ (agree _ s₀) pass mr l
  obtain ⟨w',_,m₀,m₁,_⟩ := f'.1 _ _ z
  obtain ⟨a,ax,aa,da⟩ := k₀ _ (g e x d z) m₁
  refine ⟨_,yj,yr,x,a,cut_inside ci ct (o.1 _ j₀) _ w',((ci _).mp w').2,yx,ax,aa,?_⟩
  intro s ms sq sx
  obtain ⟨m₂,m₃⟩ := (ck _).mp (dense.1 _ ax)
  obtain ⟨a',pa,sa⟩ := fits_weaken sys.iter o m₀ m₂ da ((ct _).mp ms).1
    (pass x d z s ms sq sx)
  obtain rfl := eq_pre pa (earlier_prefix sys.iter m₂ (early_mono (o.1 _ kt) m₃))
  exact sa

end IU13B1.PairedCuts
