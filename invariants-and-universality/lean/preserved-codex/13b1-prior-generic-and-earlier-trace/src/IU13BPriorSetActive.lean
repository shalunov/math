import IU13BPriorCache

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

include mt in
theorem set_active (hm : m ∈ segment V G Q)
    (legal : Triple stock ((s₀.before g).name u)) :
    ∃ w, V.mem w R ∧ V.atPair L w m ∧
      ∀ {G'}, ∀ h : Generic (internalOrder s₀.it.orderOn) G', w ∈ G' →
        ∀ B : Stock (s₀.world h), (s₀.before h).name u ∈ s₀.active h B := by
  obtain ⟨_,_,_,tab,_⟩ := mt.evaluated g stock
  obtain ⟨v,perm,eq⟩ := tab.full _ legal
  obtain ⟨b,mb,hit⟩ := (s₀.before g).name_eq.mp eq
  obtain ⟨mp,ep⟩ := (s₀.left _).mp hm.2
  have mr := (s₀.right _).mpr ⟨mp,fun _ t => (V.mem_succ _ _).mpr (.inl (ep _ t))⟩
  obtain ⟨w,y,wr,wm,pr,_,yb,z⟩ := s₀.supply g ⟨hm.1,mr⟩ (earlier_prefix s₀.it mp ep)
    mb perm (fun _ l => (not_self V a (ep _ ⟨_,l⟩)).elim)
  refine ⟨w,wr,wm,?_⟩
  intro G' h mw B
  have hy := s₀.restrict_mem h ⟨mw,wr⟩ pr
  have bh := (s₀.before_meets h).weak _ _ hy mb.2 yb
  have val : (s₀.before h).name v = (s₀.before h).name u := (s₀.before h).name_eq.mpr ⟨_,bh,hit⟩
  obtain ⟨_,_,_,t',_⟩ := mt.evaluated h B
  exact val ▸ s₀.active_name h B t' ⟨mw,wr⟩ z

include mt in
theorem active_slot (hp : p ∈ G) (j : V.atPair p a u) :
    (s₀.before g).name u ∈ s₀.active g stock := by
  obtain ⟨x,c⟩ := prefix_exists V p (V.succ a)
  obtain ⟨ok,k,_⟩ := s₀.it.projections.restrict _ s₀.next _ _ (g.valid _ hp) c
  obtain ⟨_,_,_,t',_⟩ := mt.evaluated g stock
  exact s₀.active_name g stock t' ⟨g.weaker _ hp _ ⟨g.valid _ hp,ok,k⟩,
    (s₀.right _).mpr ⟨ok,prefix_early c⟩⟩ ((c _).mpr ⟨j,_,_,rfl,(V.mem_succ _ _).mpr (.inr rfl)⟩)

end IU13B1.Prior
