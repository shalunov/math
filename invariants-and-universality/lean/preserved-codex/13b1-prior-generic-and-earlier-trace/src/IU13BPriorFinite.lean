import IU13BPriorReproduce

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

variable (gr : GraphName (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k₀) car))
    ((checkInclusion s₀.site (s₀.before g)).j a) (filterObj s₀.site (s₀.before g))
    ((checkInclusion s₀.site (s₀.before g)).j R) f₂)


variable {J₃ d₃ μ₃ m₃ : (s₀.world g).obj}
    (k₃ : Cut (s₀.world g) P₂ d₃ J₃)
    (d₃' : (s₀.world g).mem d₃ (s₀.world g).omegaTwo)
    (sub₃ : (s₀.world g).sub R₂ J₃)
    (run₃ : Relay sys sys₂ (checkInclusion s₀.site (s₀.before g)) p
      (FirstRelay s₀ g stock V₀ ρ₀ Q₂ R₂) dd d₃' k₀ k₃ m₃ μ₃)

theorem contained (V : ZFCModel.{0}) (a : V.obj) (n : Nat) : V.sub a (advanceBy V a n) := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih => exact fun x m => (V.mem_succ (advanceBy V a n) x).mpr (.inl (ih x m))

theorem finite_low (V : ZFCModel.{0}) (n : Nat) :
    V.mem (advanceBy V (V.succ V.empty) n) V.omegaOne ∧
    V.mem V.empty (advanceBy V (V.succ V.empty) n) := by
  have m : V.mem (advanceBy V (V.succ V.empty) n) V.omega := by
    induction n with
    | zero => exact V.laws.infinity.1.2 _ V.laws.infinity.1.1
    | succ n ih => exact V.laws.infinity.1.2 _ ih
  exact ⟨V.laws.omegaOne_spec.1.1.1 _ V.laws.omegaOne_spec.2.1 _ m,
    contained V _ n _ ((V.mem_succ _ _).mpr (.inr rfl))⟩

include mt sys gr ai stock in
theorem finite [Countable V.obj] (hp : (s₀.world g).mem p₂ Y₀)
    (n : Nat) (size : advanceBy V (V.succ a) n = d) :
    let M := s₀.world g
    let N := Cross.graph (tail_order _ (cut_order s₀.it.orderOn k₀) car)
    ∃ Q' R' J' m μ, Cut M P₂ M.empty Q' ∧ Cut M P₂ (M.succ M.empty) R' ∧
      ∃ c : Cut M P₂ (advanceBy M (M.succ M.empty) n) J',
        Reproduce N (Cross.graph (cut_order sys₂.iter.orderOn c)) p₂ m f₂ Q' R' μ := by
  intro M N
  subst d
  have := extension_countable s₀.site (s₀.before g)
  let e := checkInclusion s₀.site (s₀.before g)
  obtain ⟨p,⟨jp,q,mq,pr⟩,rfl⟩ := (car _).mp hp
  obtain ⟨V₀,b⟩ := quotient_set e R Q a (filter_mem s₀.site (s₀.before g))
    (fun _ i => (s₀.before g).valid _ i)
  obtain ⟨L₀⟩ := triple_presentation stock
  obtain ⟨ρ,lk'⟩ := link_exists s₀ g stock b L₀
  obtain ⟨Q',c⟩ := cut_exists M P₂ M.empty
  obtain ⟨R',r⟩ := cut_exists M P₂ (M.succ M.empty)
  have low : M.mem M.empty M.omegaTwo := M.laws.omegaTwo_spec.1.1.1 _ M.laws.omegaTwo_spec.2.1 _
    (M.laws.omegaOne_spec.1.1.1 _ M.laws.omegaOne_spec.2.1 _ M.laws.infinity.1.1)
  obtain ⟨s',_,_,_,_,mt'⟩ := mount sys₂ low c r
  obtain ⟨_,_,start⟩ := first_relay sys s₀ g stock mt b lk' sys₂ s' mt'
    (p := p) ⟨((k₀ _).mp jp).1,q,mq,pr⟩
  obtain ⟨J₀,J',m,μ,k,k',_,_,active⟩ := reach sys e sys₂ start (stable_start s₀ g stock) n
  have eq : J₀ = J := V.laws.ext _ _ fun _ => (k _).trans (k₀ _).symm
  subst J₀
  exact ⟨Q',R',J',m,μ,c,r,k',reproduce sys s₀ g stock k₀ (advance_ok s₀.next n)
    ai car mt b lk' sys₂ s' mt' gr k' (advance_ok s'.next n)
    (cut_inside r k' (contained M _ n)) active jp⟩

end IU13B1.Prior
