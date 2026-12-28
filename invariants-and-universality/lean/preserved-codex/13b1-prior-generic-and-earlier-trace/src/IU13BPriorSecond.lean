import IU13BPriorDirect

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

open IU13B1.BranchLift
variable (sys : System V P L T D φ ψ)
    (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (stock : Stock (s₀.world g))
variable {Y₀ A₂ h₂ p₂ : (s₀.world g).obj}
  (k₀ : Cut V P d J) (dd : V.mem d V.omegaTwo) (ai : V.mem a d)
  (car : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀)
  (mt : Mounted s₀ X Y U H)
variable {P₂ L₂ T₂ D₂ f₂ : (s₀.world g).obj} {φ' ψ' : Formula}


variable {Z₂ : Set (s₀.world g).obj}
  (z₂ : Generic (internalOrder (tail_order _ (cut_order s₀.it.orderOn k₀) car)) Z₂)

variable {Z' : Set (s₀.world g).obj} (z' : Generic (tripleOrder stock) Z')
variable {V₀ ρ₀ : (s₀.world g).obj}
  (cv : Carrier (checkInclusion s₀.site (s₀.before g)) R a (segment V G Q) V₀)
  (lk : Link s₀ g stock V₀ ρ₀)

variable {G₁ : Set V.obj} (h : Generic (internalOrder s₀.it.orderOn) G₁)
  (N : Presentation (tripleOrder stock))
variable {Q₂ R₂ X₃ Y₃ U₃ H₃ : (s₀.world g).obj}
    (sys₂ : System (s₀.world g) P₂ L₂ T₂ D₂ φ' ψ')
    (s₃ : Cross.Stage (s₀.world g) P₂ L₂ T₂ D₂ Q₂ R₂ (s₀.world g).empty)
    (mt₃ : Mounted s₃ X₃ Y₃ U₃ H₃)
    {G₃ G₄ : Set (s₀.world g).obj}
    (g₃ : Generic (internalOrder s₃.it.orderOn) G₃)
    (stock₃ : Stock (s₃.world g₃)) (N₃ : Presentation (tripleOrder stock₃))
    (h₃ : Generic (internalOrder s₃.it.orderOn) G₄)

variable {R₅ X₅ Y₅ U₅ H₅ : V.obj} {R₆ X₆ Y₆ U₆ H₆ m₃ m₄ μ₃ : (s₀.world g).obj}
    (s₅ : Cross.Stage V P L T D R R₅ (V.succ a)) (mt₅ : Mounted s₅ X₅ Y₅ U₅ H₅)
    (s₆ : Cross.Stage (s₀.world g) P₂ L₂ T₂ D₂ R₂ R₆ ((s₀.world g).succ (s₀.world g).empty))
    (mt₆ : Mounted s₆ X₆ Y₆ U₆ H₆)


variable (hd : Direct s₀ g stock N s₃ g₃ stock₃ N₃ p m₃)
    (cash : Cache s₀ g stock N s₃ μ₃)

def ActiveTwo (p : V.obj) (μ₃ m₄ : (s₀.world g).obj) :=
  let e := checkInclusion s₀.site (s₀.before g)
  ∀ {G₄}, ∀ h₃ : Generic (internalOrder s₃.it.orderOn) G₄, m₄ ∈ G₄ →
    ∀ B : Stock (s₆.world h₃), ∀ u, V.atPair p (V.succ a) u →
      (s₆.before h₃).name (translated (nextSite s₃) μ₃ (e.j u)) ∈ s₆.active h₃ B

include hd cash mt₅ mt₆ in
theorem second [Countable V.obj] (cm : (s₀.world g).mem m₃ R₂) :
    ∃ m₄, (s₀.world g).mem m₄ R₆ ∧ (s₀.world g).atPair L₂ m₄ m₃ ∧
      ActiveTwo s₀ g s₃ s₆ p μ₃ m₄ := by
  let e := checkInclusion s₀.site (s₀.before g)
  have := extension_countable s₀.site (s₀.before g)
  have r := (s₃.right _).mp cm
  by_cases yes : ∃ u, V.atPair p (V.succ a) u
  · obtain ⟨u,t⟩ := yes
    obtain ⟨_,y,mem⟩ := generate (internalOrder s₃.it.orderOn) (p := m₃) r.1
    obtain ⟨G₁,h,ph,c⟩ := hd y mem
    obtain ⟨k,_,_,_,eq⟩ := cash g₃ stock₃ N₃ h y c
    obtain ⟨B⟩ := stock_exists (s₅.world h)
    obtain ⟨B'⟩ := stock_exists (s₆.world y)
    obtain ⟨_,_,_,_,_,z,_⟩ := mt₅.evaluated h B
    have ok := z.valid _ (active_slot s₅ h B mt₅ ph t)
    have accept := triple_up k B' ok
    have e' : Triple B' ((s₆.before y).name (translated (nextSite s₃) μ₃ (e.j u))) :=
      (eq u) ▸ accept
    obtain ⟨w,wr,l,f'⟩ := set_active s₆ y B' mt₆ ⟨mem,cm⟩ e'
    refine ⟨w,wr,l,?_⟩
    intro G' b₀ a₀ B₀ x slot
    obtain rfl := ((s₀.it.conditions _).mp (h.valid _ ph)).1.2.1 _ _ _ t slot
    exact f' b₀ a₀ B₀
  have mr := (s₆.right _).mpr ⟨r.1,fun _ t => ((s₀.world g).mem_succ _ _).mpr (.inl (r.2 _ t))⟩
  exact ⟨_,mr,s₃.it.orderOn.refl _ r.1,fun _ _ _ _ a => (yes ⟨_,a⟩).elim⟩

end IU13B1.Prior
