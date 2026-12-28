import IU13BPriorIterate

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

variable {a' P' L' T' D' Q' R' X₀ Y₃ U₃ H₃ p₃ q₃ : V'.obj}
    {G' G₃ : Set V'.obj}
    (s₃ : Cross.Stage V' P' L' T' D' Q' R' a')
    (g₃ : Generic (internalOrder s₃.it.orderOn) G₃)
    (stock₃ : Stock (s₃.world g₃))
    (mt₃ : Mounted s₃ X₀ Y₃ U₃ H₃)
    (l' : Inclusion (s₀.world g) (s₃.world g₃)) (ont : Function.Surjective l'.j)
    (N : Presentation (tripleOrder stock)) (N' : Presentation (tripleOrder stock₃))
variable {G₁ : Set V.obj}


def Recurs (s₀ : Cross.Stage V P L T D Q R a)
    (s₃ : Cross.Stage V' P' L' T' D' Q' R' a') (p : V.obj)
    (h : Generic (internalOrder s₀.it.orderOn) G₁)
    (h' : Generic (internalOrder s₃.it.orderOn) G') :=
  ∃ R₂ R₄, ∃ s₂ : Cross.Stage V P L T D R R₂ (V.succ a),
    ∃ s₄ : Cross.Stage V' P' L' T' D' R' R₄ (V'.succ a'),
      ∃ l : Inclusion (s₂.world h) (s₄.world h'), Function.Surjective l.j ∧
        Passage s₂ h s₄ h' l p

variable {G₂ : Set V.obj} {G₄ : Set V'.obj} {φ₃ ψ₃ : Formula}
variable (sys₃ : System V' P' L' T' D' φ₃ ψ₃)
include sys sys₃ in
theorem recurs [Countable V.obj] [Countable V'.obj]
    {h : Generic (internalOrder s₀.it.orderOn) G₁}
    {h' : Generic (internalOrder s₃.it.orderOn) G'}
    (w : Coupled s₀ g stock s₃ g₃ stock₃ l' N N' h h') (p₁ : p ∈ G₁) :
    Recurs s₀ s₃ p h h' := by
  obtain ⟨_,c⟩ := cut_exists V P (V.succ (V.succ a))
  obtain ⟨s₂,_,_,_,_,mt₂⟩ := mount sys s₀.next s₀.right c
  obtain ⟨_,c'⟩ := cut_exists V' P' (V'.succ (V'.succ a'))
  obtain ⟨s₄,_,_,_,_,mt₄⟩ := mount sys₃ s₃.next s₃.right c'
  exact ⟨_,_,s₂,s₄,iterate sys s₀ g stock s₃ g₃ stock₃ l' N N' s₂ mt₂ s₄ mt₄ w p₁⟩

include mt z' in
theorem fixed [Countable V.obj]
    (h : Generic (internalOrder s₀.it.orderOn) G₁)
    (w : Pulse s₀ g stock N z' h)
    (e : Generic (internalOrder s₀.it.orderOn) G₂)
    (eq : segment V G₁ R = segment V G₂ R) :
    Pulse s₀ g stock N z' e := by
  obtain ⟨_,b⟩ := quotient_set (checkInclusion s₀.site (s₀.before g)) R Q a
    (filter_mem s₀.site (s₀.before g)) (fun _ i => (s₀.before g).valid _ i)
  obtain ⟨ρ',l⟩ := link_exists s₀ g stock b N
  have sub : V.sub a (V.succ a) := fun _ t => (V.mem_succ _ _).mpr (.inl t)
  have seg : segment V G₁ Q = segment V G₂ Q :=
    (segment_twice s₀.left s₀.right sub).symm.trans
      ((congrArg (fun z => segment V z Q) eq).trans (segment_twice s₀.left s₀.right sub))
  refine fire s₀ g stock mt z' b l N e (w.1.trans seg) ?_
  rw [←eq]
  ext x
  constructor
  · intro vx
    obtain ⟨p,⟨ip,_⟩,rfl⟩ := (b _).mp vx.1
    exact (projected_iff _ _).mpr ⟨(w.2.1 _ ip).mpr ((beat s₀ g stock z' b l ip).mp vx),ip⟩
  rintro ⟨p,⟨py,ip⟩,rfl⟩
  exact (beat s₀ g stock z' b l ip).mpr ((w.2.1 _ ip).mp py)

include mt mt₃ ont in
theorem freeze [Countable V.obj] [Countable V'.obj]
    (h : Generic (internalOrder s₀.it.orderOn) G₁)
    (h' : Generic (internalOrder s₃.it.orderOn) G')
    (w : Coupled s₀ g stock s₃ g₃ stock₃ l' N N' h h')
    (e : Generic (internalOrder s₀.it.orderOn) G₂)
    (e' : Generic (internalOrder s₃.it.orderOn) G₄)
    (eq : segment V G₁ R = segment V G₂ R)
    (eq' : segment V' G' R' = segment V' G₄ R') :
    Coupled s₀ g stock s₃ g₃ stock₃ l' N N' e e' := by
  obtain ⟨_,z,y,w₀,w₁,_⟩ := w
  exact couple s₀ g stock z s₃ g₃ stock₃ l' ont N N' y
    (fixed s₀ g stock mt z N h w₀ e eq) (fixed s₃ g₃ stock₃ mt₃ y N' h' w₁ e' eq')


end IU13B1.Prior
