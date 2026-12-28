import IU13BPrefixEngaged

namespace IU13B1.Causal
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
variable {δ : Rule}
variable {o : V.obj}
variable {β : V.obj}
variable (w₀ : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (tr : Translation M B₀ d A U f b π v W j K β μ R S D T σ)
variable {Ω₁ : IU11121.Forcing.Order V.toSets} {M₁ : Presentation Ω₁}
variable {h : V.obj}
variable (nxt : Next B₀ A U W D k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)
variable {U₀ ρ₀ f₀ f' u' g' z' C' B' τ' t' U' : V.obj} {A₀ : Stock V}
variable {Rel : Set V.obj → Set V.obj → Prop}
variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable {φ₀ ψ₀ : Formula} {u₁ v₂ : V.obj}

def RootStep (M : Presentation Ω) (sys : System V P L T D φ ψ)
    (I a d p τ h C' f₀ Q R : V.obj) (l₀ : List Formula) :=
  ∃ H A U f b π s r v X Y Z₀ W t j,
    Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀ ∧
    Rise.Ready V P L A ∧ V.mem I A ∧ Locked V M.carrier I A f a ∧
    Persistent M sys I a d A U f b π v W j t ∧
    ∀ k J, V.sub t k → ∀ hk : V.mem k V.omegaOne, ∀ cut : Cut V P k J,
      ∀ l B, V.Map l V.omega B →
        Engaged M sys cut (V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ hk)
          h C' f₀ Q R a d A U f b π v W j p t l

open IU13B1.BranchLift
variable (sys : System V P L T D φ ψ)
    (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (stock : Stock (s₀.world g))
variable {Y₀ A₂ h₂ p₂ : (s₀.world g).obj}
  (k₀ : Cut V P d J) (dd : V.mem d V.omegaTwo) (ai : V.mem a d)
  (car : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀)
  (mt : Mounted s₀ X Y U H)
variable {P₂ L₂ T₂ D₂ f₂ : (s₀.world g).obj} {φ' ψ' : Formula}

include sys stock mt ai dd in
theorem root_step [Countable V.obj] (hp : (s₀.world g).mem p₂ Y₀)
    (sys₂ : System (s₀.world g) P₂ L₂ T₂ D₂ φ' ψ')
    (gr : GraphName (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k₀) car))
      ((checkInclusion s₀.site (s₀.before g)).j a) (filterObj s₀.site (s₀.before g))
      ((checkInclusion s₀.site (s₀.before g)).j R) f₂)
    (pair : Pairing (s₀.world g) h₂) (bl : Blocks sys₂ A₂ h₂)
    (τ₂ : (s₀.world g).obj) (ls : List Formula) :
    let M := s₀.world g
    let e := checkInclusion s₀.site (s₀.before g)
    let B := Cross.graph (tail_order e (cut_order s₀.it.orderOn k₀) car)

    let I := filterObj s₀.site (s₀.before g)
    ∃ Q' R', Cut M P₂ M.empty Q' ∧ Cut M P₂ (M.succ M.empty) R' ∧
      RootStep B sys₂ I (e.j a) (e.j d) p₂ τ₂ h₂ A₂ f₂ Q' R' (missed :: ls) := by
  intro M e B I
  have := extension_countable s₀.site (s₀.before g)
  obtain ⟨C₂,u⟩ := quotient_set e R Q a (filter_mem s₀.site (s₀.before g))
    (fun _ i => (s₀.before g).valid _ i)
  obtain ⟨N⟩ := triple_presentation stock
  obtain ⟨ρ₂,lk⟩ := link_exists s₀ g stock u N
  obtain ⟨op,live⟩ := opened sys s₀ g stock k₀ dd ai car u mt lk hp
  have rec' : Overlap.Recorded B stock C₂ ρ₂ f₂ := fun z y eq _ _ hx hy =>
    Overlap.graph_at s₀ g stock k₀ car u mt lk z y eq gr hx hy
  obtain ⟨Q',l⟩ := cut_exists M P₂ M.empty
  obtain ⟨R',r⟩ := cut_exists M P₂ (M.succ M.empty)
  have low : M.mem M.empty M.omegaTwo := M.laws.omegaTwo_spec.1.1.1 _ M.laws.omegaTwo_spec.2.1 _
    (M.laws.omegaOne_spec.1.1.1 _ M.laws.omegaOne_spec.2.1 _ M.laws.infinity.1.1)
  obtain ⟨s',_,_,_,_,mt'⟩ := mount sys₂ low l r
  have o := ordinal_up e (ord_mem V.laws.omegaTwo_spec.1.1 dd)
  obtain ⟨T₀,R₀,v₀,b₀,be⟩ := baseData M B.carrier I
  obtain ⟨_,A',_,_,_,_,_,_,_,_,_,_,_,_,_,w,ready,params,_⟩ :=
    Overlap.common sys₂ B ((e.mem _ _).mpr ai) o p₂ τ₂ (missed :: ls) [I,T₀,R₀,v₀,b₀]
  have shape (x) (m : M.mem x B.carrier) (v : M.mem x A') :=
    Hulls.entries sys.iter k₀ car w.main.collapse.hull x ((B.valid _).mp m) v
  have pf := params I (List.Mem.head _)
  obtain ⟨_,_,hi⟩ := w.high
  have lock := locked (a := e.j a) w.main.collapse hi.transitive be params
  have pre (x) : M.mem x I ↔ M.mem x B.carrier ∧ early M x (e.j a) :=
    (prior_set s₀ g k₀ dd ai car x).trans (and_congr_left fun _ => (B.valid _).symm)
  have sub : M.sub (M.succ (e.j a)) (e.j (V.succ a)) := by
    intro x m
    rcases (M.mem_succ _ _).mp m with b'|rfl
    · obtain ⟨y,h,rfl⟩ := (e.members _ _).mp b'
      exact (e.mem _ _).mpr ((V.mem_succ _ _).mpr (.inl h))
    exact (e.mem _ _).mpr ((V.mem_succ _ _).mpr (.inr rfl))
  refine ⟨Q',R',l,r,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,w,ready,pf,lock,
    persistent w sys₂ pre (fun z => forced_prior s₀ g k₀ dd ai car z) pf o shape,?_⟩
  intro k J tk hk cut l₁ B₁ ml
  refine engage w sys₂ s' mt' op live rec' pair bl o ((B.valid _).mpr hp) shape pre
    (fun z => forced_prior s₀ g k₀ dd ai car z) pf lock ?_ ?_ hk tk cut ml
  · intro x y m j
    exact viable_value s₀ g stock k₀ car mt ((B.valid _).mp m) j
  intro Z F zz yy eq x m ex
  exact first_order s₀ g stock k₀ car u lk yy zz eq ((B.valid _).mp m) (early_mono sub ex)

end IU13B1.Causal
