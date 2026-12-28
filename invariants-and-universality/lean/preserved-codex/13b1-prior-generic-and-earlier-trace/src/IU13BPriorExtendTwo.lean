import IU13BPriorAdvance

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



variable (gr : GraphName (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k₀) car))
    ((checkInclusion s₀.site (s₀.before g)).j a) (filterObj s₀.site (s₀.before g))
    ((checkInclusion s₀.site (s₀.before g)).j R) f₂)


include ai dd gr mt mt₃ in
theorem extend_two [Countable V.obj] (jp : V.mem p J)
    (pair : TwoRows s₀ g stock N s₃ g₃ stock₃ N₃ s₅ s₆ p μ₃ h₃) :
    Advance s₀ g stock k₀ car N s₃ g₃ stock₃ N₃ s₅ s₆ p
      ((checkInclusion s₀.site (s₀.before g)).j p) μ₃ f₂ h₃ := by
  let e := checkInclusion s₀.site (s₀.before g)
  have := extension_countable s₀.site (s₀.before g)
  obtain ⟨G₂,y,m,eq,c,one,two,r⟩ := pair
  have o := ord_mem V.laws.omegaTwo_spec.1.1 dd
  have cut : Cut V J a Q := fun _ => ⟨fun j =>
    ⟨cut_inside s₀.left k₀ (o.1 _ ai) _ j,((s₀.left _).mp j).2⟩,fun j =>
      (s₀.left _).mpr ⟨((k₀ _).mp j.1).1,j.2⟩⟩
  have z := quotient_generic (cut_order s₀.it.orderOn k₀) (cut_projection s₀.it o k₀)
    s₀.here cut s₀.site (s₀.before g) (segment_generic s₀.it dd k₀ y)
    (eq.trans (segment_twice s₀.left k₀ (o.1 _ ai)).symm) car
  refine ⟨G₂,y,z,rfl,⟨_,⟨m,jp⟩,rfl⟩,eq,c,one,two,r,?_⟩
  obtain ⟨Z₁,a₁,a₂,pl,pr,_⟩ := c
  obtain ⟨W,v⟩ := quotient_set e R Q a (filter_mem s₀.site (s₀.before g))
    (fun _ i => (s₀.before g).valid _ i)
  obtain ⟨ρ',lk'⟩ := link_exists s₀ g stock v N
  have sub : V.sub (V.succ a) d := fun _ i => ((V.mem_succ _ _).mp i).elim
    (o.1 _ ai _) (fun u => u.symm ▸ ai)
  have rel := recombine s₀ g stock a₁ v lk' y N pl
  have yes : projected e (segment V G₂ R) =
      Motion.View (s₀.world g) W (projected e (segment V G₂ J)) := by
    ext x
    constructor
    · intro b
      have h : x ∈ Pull (s₀.world g) W ρ' Z₁ := rel.symm ▸ b
      refine ⟨h.1,?_⟩
      obtain ⟨q,t,rfl⟩ := b
      exact ⟨_,⟨t.1,cut_inside s₀.right k₀ sub _ t.2⟩,rfl⟩
    rintro ⟨i,q,t,rfl⟩
    obtain ⟨p,v',b⟩ := (v _).mp i
    obtain rfl := e.inj _ _ b
    exact ⟨_,⟨t.1,v'.1⟩,rfl⟩
  have st := from_root s₃ g₃ stock₃ N₃ h₃ a₂ pr
  have st' : Starts _ Q₂ R₂ G₄ Z₁ :=
    fun q i => (and_iff_left i).symm.trans (st _ i)
  intro x x' hx hy
  exact (Overlap.graph_at s₀ g stock k₀ car v mt lk' z a₁ (rel.trans yes) gr hx hy).trans
    (origin_graph s₃ mt₃ a₁ st' x x')

end IU13B1.Prior
