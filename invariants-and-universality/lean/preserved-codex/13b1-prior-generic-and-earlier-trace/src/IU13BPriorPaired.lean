import IU13BPriorRegistered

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

include sys stock mt ai dd in
theorem paired_run [Countable V.obj] (hp : (s₀.world g).mem p₂ Y₀)
    (sys₂ : System (s₀.world g) P₂ L₂ T₂ D₂ φ' ψ')
    (gr : GraphName (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k₀) car))
      ((checkInclusion s₀.site (s₀.before g)).j a) (filterObj s₀.site (s₀.before g))
      ((checkInclusion s₀.site (s₀.before g)).j R) f₂)
    (pair : Pairing (s₀.world g) h₂) (bl : Blocks sys₂ A₂ h₂)
    (τ₂ : (s₀.world g).obj) (ls : List Formula)
    (l₂ B₂ : (s₀.world g).obj) (ml : (s₀.world g).Map l₂ (s₀.world g).omega B₂) :
    let M := s₀.world g
    let e := checkInclusion s₀.site (s₀.before g)
    let B := Cross.graph (tail_order e (cut_order s₀.it.orderOn k₀) car)

    let I := filterObj s₀.site (s₀.before g)
    ∃ Q' R', Cut M P₂ M.empty Q' ∧ Cut M P₂ (M.succ M.empty) R' ∧
      Paired B sys₂ I (e.j a) (e.j d) p₂ τ₂ h₂ A₂ f₂ Q' R' l₂ ls := by
  intro M e B I

  have := extension_countable s₀.site (s₀.before g)
  have o := ordinal_up e (ord_mem V.laws.omegaTwo_spec.1.1 dd)
  have shape (H A) (h : Hull M H A (Causal.missed :: Supports.forms ls)) (x) (m : M.mem x B.carrier)
      (v : M.mem x A) := Hulls.entries sys.iter k₀ car h x ((B.valid _).mp m) v
  have rule : EntryRule B := by
    intro Z z x hx
    exact Supports.tail_entries sys s₀ g k₀ ai dd car z ((B.valid _).mp hx)
  obtain ⟨p,c,H',A',_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,le,cp,w,ready,pf,lock,mc,fy,book⟩ :=
    registered B sys₂ rule ml (rich sys s₀ g k₀ dd ai car) ((B.valid _).mpr hp) τ₂ I
      ((e.mem _ _).mpr ai) o ls shape (fun z => verdict sys s₀ g k₀ dd ai car z)
  obtain ⟨C₂,u⟩ := quotient_set e R Q a (filter_mem s₀.site (s₀.before g))
    (fun _ i => (s₀.before g).valid _ i)
  obtain ⟨N⟩ := triple_presentation stock
  obtain ⟨ρ₂,lk⟩ := link_exists s₀ g stock u N
  obtain ⟨op,live⟩ := opened sys s₀ g stock k₀ dd ai car u mt lk cp.1
  have rec' : Overlap.Recorded B stock C₂ ρ₂ f₂ := fun z y eq _ _ hx hy =>
    Overlap.graph_at s₀ g stock k₀ car u mt lk z y eq gr hx hy
  obtain ⟨Q',l⟩ := cut_exists M P₂ M.empty
  obtain ⟨R',r⟩ := cut_exists M P₂ (M.succ M.empty)
  have low : M.mem M.empty M.omegaTwo := M.laws.omegaTwo_spec.1.1.1 _ M.laws.omegaTwo_spec.2.1 _
    (M.laws.omegaOne_spec.1.1.1 _ M.laws.omegaOne_spec.2.1 _ M.laws.infinity.1.1)
  obtain ⟨s',_,_,_,_,mt'⟩ := mount sys₂ low l r
  have loc := shape H' A' w.main.collapse.hull
  have pre (x) : M.mem x I ↔ M.mem x B.carrier ∧ early M x (e.j a) :=
    (prior_set s₀ g k₀ dd ai car x).trans (and_congr_left fun _ => (B.valid _).symm)
  have sub : M.sub (M.succ (e.j a)) (e.j (V.succ a)) := by rw [e.succ]; exact fun _ m => m
  have pers := persistent w sys₂ pre (fun z => forced_prior s₀ g k₀ dd ai car z) pf o loc
  refine ⟨Q',R',l,r,p,c,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,le,cp,w,ready,pf,lock,mc,fy,book,pers,?_⟩
  intro k J tk hk cut l₁ B₁ ml
  refine coupled_over_master w sys₂ s' mt' cp op live rec' pair bl o ((B.valid _).mpr le.1)
    loc pre (fun z => forced_prior s₀ g k₀ dd ai car z) pf lock ?_ ?_ hk tk cut ml
  · intro x y m j
    exact viable_value s₀ g stock k₀ car mt ((B.valid _).mp m) j
  intro Z F zz yy eq x m ex
  exact first_order s₀ g stock k₀ car u lk yy zz eq ((B.valid _).mp m) (early_mono sub ex)


end IU13B1.Prior
