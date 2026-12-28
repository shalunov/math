import IU13BPriorRestriction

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



variable {τ₂ U₂ : (s₀.world g).obj}
    (zz : Generic (internalOrder (tail_order _ (cut_order s₀.it.orderOn k₀) car))
      (Tail.projected (checkInclusion s₀.site (s₀.before g)) (Cross.segment V G J)))
    (pair : Pairing (s₀.world g) h₂)
    (ev : Evaluator (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k₀) car)) h₂ (s₀.world g).empty ((s₀.world g).succ (s₀.world g).one)
      (s₀.world g).empty U₂)
    (rel : Reliable (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k₀) car)) h₂ p₂ τ₂)
    (tr : Short.Trace (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k₀) car)) A₂ f₂ U₂ τ₂ p₂)
    (pz : p₂ ∈ Tail.projected (checkInclusion s₀.site (s₀.before g)) (Cross.segment V G J))
include sys stock mt gr pair ev rel tr pz zz in
theorem bounded [Countable V.obj] (n : Nat)
    (cut : Cut V P (advanceBy V (V.succ a) n) I)
    (subsetCond : V.sub I J) (codeEarly : EarlyCode (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k₀) car)) zz τ₂ (((checkInclusion s₀.site (s₀.before g))).j I)) :
    AtOne sys₂ A₂ := by
  let M := s₀.world g
  let e := (checkInclusion s₀.site (s₀.before g))
  have := extension_countable s₀.site (s₀.before g)
  let b := advanceBy V (V.succ a) n
  have hi := advance_ok s₀.next n
  have ab : V.mem a b := contained V _ n _ ((V.mem_succ _ _).mpr (.inr rfl))
  have o := ord_mem V.laws.omegaTwo_spec.1.1 hi
  have part : Cut V I a Q := fun _ => ⟨fun j =>
    ⟨cut_inside s₀.left cut (o.1 _ ab) _ j,((s₀.left _).mp j).2⟩,fun j =>
      (s₀.left _).mpr ⟨((cut _).mp j.1).1,j.2⟩⟩
  obtain ⟨_,cv'⟩ := quotient_set e I Q a (filter_mem s₀.site (s₀.before g))
    (fun _ i => (s₀.before g).valid _ i)
  let N := Cross.graph (tail_order e (cut_order s₀.it.orderOn cut) cv')
  have z' := quotient_generic (cut_order s₀.it.orderOn cut) (cut_projection s₀.it o cut)
    s₀.here part s₀.site (s₀.before g) (segment_generic s₀.it hi cut g)
    (segment_twice s₀.left cut (o.1 _ ab)).symm cv'
  obtain ⟨f',gr'⟩ := graph_name N (e.j a) (filterObj s₀.site (s₀.before g)) (e.j R)
  have eqDeck := projection_cut (G := G) e subsetCond
  have act : EarlyCode (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k₀) car)) zz τ₂ (e.j I) := codeEarly
  have low := IU13B1.Prior.restriction (M := (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k₀) car))) (X := e.j I) (A := A₂) (p := p₂) (f := f₂)
    (f' := f') (τ := τ₂) N zz z' eqDeck act
    pair ev rel tr pz gr gr'
  obtain ⟨u,q,σ,ev',qg,rel',tr'⟩ := low
  obtain ⟨Q',R',J',m,μ,c,r,k,rep⟩ := finite sys s₀ g stock cut ab cv' mt sys₂ gr'
    (z'.valid _ qg) n rfl
  have h := finite_low M n
  exact promote_trace sys₂ c r h.1 h.2 k rep pair ev' rel' tr'


end IU13B1.Prior
