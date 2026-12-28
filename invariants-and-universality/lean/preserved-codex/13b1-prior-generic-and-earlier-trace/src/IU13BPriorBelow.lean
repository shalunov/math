import IU13BPriorFullScan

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

def Shorter (A₂ h₂ τ₂ : (s₀.world g).obj) :=
  let M := s₀.world g
  let e := (checkInclusion s₀.site (s₀.before g))
  ∃ b I, V.mem a b ∧ V.mem b d ∧ V.sub I J ∧
    ∃ cut : Cut V P b I, ∃ Y, ∃ cv : Carrier e I a (Cross.segment V G Q) Y,
      let N := Cross.graph (tail_order e (cut_order s₀.it.orderOn cut) cv)
      ∃ z : Generic (internalOrder (tail_order e (cut_order s₀.it.orderOn cut) cv))
        (Tail.projected e (Cross.segment V G I)),
      ∃ f U q σ, GraphName N (e.j a) (filterObj s₀.site (s₀.before g)) (e.j R) f ∧
        Evaluator N h₂ M.empty (M.succ M.one) M.empty U ∧
        q ∈ Tail.projected e (Cross.segment V G I) ∧ Reliable N h₂ q σ ∧
        Short.Trace N A₂ f U σ q ∧
        ∃ j : Inclusion (extension N z)
          (extension (Cross.graph (tail_order e (cut_order s₀.it.orderOn k₀) car)) zz),
          (∀ x, j.j ((checkInclusion N z).j x) =
            (checkInclusion (Cross.graph (tail_order e (cut_order s₀.it.orderOn k₀) car)) zz).j x) ∧
          j.j (z.name σ) = zz.name τ₂

include gr pair ev rel tr pz dd in
theorem below (ab : V.mem a b) (bd : V.mem b d) (ct : Cut V P b I)
    (small : EarlyCode (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k₀) car)) zz τ₂ ((checkInclusion s₀.site (s₀.before g)).j I)) :
    Shorter s₀ g k₀ car zz A₂ h₂ τ₂ := by
  let e := (checkInclusion s₀.site (s₀.before g))
  let M := s₀.world g
  have o := ord_mem V.laws.omegaTwo_spec.1.1 dd
  have sub := cut_inside ct k₀ (o.1 _ bd)
  have hi := V.laws.omegaTwo_spec.1.1.1 _ dd _ bd
  have ob := ord_mem o bd
  have part : Cut V I a Q := fun _ => ⟨fun j =>
    ⟨cut_inside s₀.left ct (ob.1 _ ab) _ j,((s₀.left _).mp j).2⟩,fun j =>
      (s₀.left _).mpr ⟨((ct _).mp j.1).1,j.2⟩⟩
  obtain ⟨_,cv'⟩ := quotient_set e I Q a (filter_mem s₀.site (s₀.before g))
    (fun _ i => (s₀.before g).valid _ i)
  let N := Cross.graph (tail_order e (cut_order s₀.it.orderOn ct) cv')
  have z := quotient_generic (cut_order s₀.it.orderOn ct) (cut_projection s₀.it ob ct)
    s₀.here part s₀.site (s₀.before g) (segment_generic s₀.it hi ct g)
    (segment_twice s₀.left ct (ob.1 _ ab)).symm cv'
  obtain ⟨f',gr'⟩ := graph_name N (e.j a) (filterObj s₀.site (s₀.before g)) (e.j R)
  obtain ⟨F,v,σ,s⟩ := small
  have deck := projection_cut (G := G) e sub
  rw [←deck] at v
  obtain ⟨j,t,k,_⟩ := embed_extension N z v
  let L := Cross.graph (tail_order e (cut_order s₀.it.orderOn k₀) car)
  have bit (x y) (hx : real M x) (hy : real M y)
      (u : (extension N z).atPair (z.name f') (check N z x) (check N z y)) :
      (extension L zz).atPair (zz.name f₂) (check L zz x) (check L zz y) := by
    obtain ⟨r,hg,slot⟩ := (gr' z x y hx hy).mp u
    rw [deck] at hg
    exact (gr zz _ _ hx hy).mpr ⟨_,hg.1,slot⟩
  obtain ⟨U',q,u,m,l,a⟩ := lower_trace zz z j k ((t σ).trans s) pair ev rel tr pz bit
  exact ⟨b,I,ab,bd,sub,ct,_,cv',z,f',U',q,σ,gr',u,m,l,a,j,k,(t σ).trans s⟩

end IU13B1.Prior
