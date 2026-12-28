import IU13BPriorRelayStep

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


variable (base : Inclusion V V') {μ' τ' : V'.obj}
    (co : ∀ x, l'.j ((checkInclusion s₀.site (s₀.before g)).j x) =
      (checkInclusion s₃.site (s₃.before g₃)).j (base.j x))
    (fl : l'.j (filterObj s₀.site (s₀.before g)) = (s₃.before g₃).name μ')

variable {φ₃ ψ₃ : Formula} (sys₃ : System V' P' L' T' D' φ₃ ψ₃)
variable {m' : V'.obj} {rule : Set V.obj → Set V'.obj → Prop}

variable (ok : Relay sys sys₃ base p rule s₀.here s₃.here s₀.left s₃.left m' μ')

noncomputable def advanceBy (V : ZFCModel.{0}) (a : V.obj) : Nat → V.obj
  | 0 => a
  | n+1 => V.succ (advanceBy V a n)

theorem advance_ok (o : V.mem a V.omegaTwo) (n : Nat) :
    V.mem (advanceBy V a n) V.omegaTwo := by
  induction n with
  | zero => exact o
  | succ n ih => exact next_coord ih

theorem advance_nat (n : Nat) : V.mem (advanceBy V V.empty n) V.omega := by
  induction n with
  | zero => exact V.laws.infinity.1.1
  | succ n ih => exact V.laws.infinity.1.2 _ ih

theorem reach [Countable V.obj] [Countable V'.obj] {oa : V.mem a V.omegaTwo}
    {oa' : V'.mem a' V'.omegaTwo} {ct : Cut V P a Q} {ct' : Cut V' P' a' Q'}
    (first : Relay sys sys₃ base p rule oa oa' ct ct' m' μ')
    (b : StableAt V V' Q rule) (n : Nat) :
    ∃ J J' m τ, ∃ c : Cut V P (advanceBy V a n) J, ∃ c' : Cut V' P' (advanceBy V' a' n) J',
      StableAt V V' J rule ∧ V'.atPair L' m m' ∧
      Relay sys sys₃ base p rule (advance_ok oa n) (advance_ok oa' n) c c' m τ := by
  induction n with
  | zero => exact ⟨_,_,_,_,ct,ct',b,sys₃.iter.orderOn.refl _ ((ct' _).mp first.1).1,first⟩
  | succ n ih =>
    obtain ⟨J,J',m,τ,c,c',st,l,r⟩ := ih
    obtain ⟨_,d⟩ := cut_exists V P (V.succ (advanceBy V a n))
    obtain ⟨_,d'⟩ := cut_exists V' P' (V'.succ (advanceBy V' a' n))
    obtain ⟨w,_,_,_,_,hw⟩ := mount sys (advance_ok oa n) c d
    obtain ⟨w',_,_,_,_,hw'⟩ := mount sys₃ (advance_ok oa' n) c' d'
    obtain ⟨_,_,le,k⟩ := relay_step sys w hw w' hw' base sys₃ r st
    have sub := cut_inside c d (fun _ h => (V.mem_succ _ _).mpr (.inl h))
    exact ⟨_,_,_,_,d,d',stable_more st sub,sys₃.iter.orderOn.transitive _ _ _
      ((d' _).mp k.1).1 ((c' _).mp r.1).1 ((ct' _).mp first.1).1 le l,k⟩

end IU13B1.Prior
