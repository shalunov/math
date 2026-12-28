import ImageTrace1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P : InternalForcing M} {b c I σ H U V : ZFSet.{u}}

def HitsAt (P : InternalForcing M) (U V i p : ZFSet.{u}) :=
  ∃ q ∈ P.carrier, pair p q ∈ P.orderCode ∧ (pair i q ∈ U ∨ pair i q ∈ V)

structure SignedBank (P : InternalForcing M) (I b σ U V : ZFSet.{u}) : Prop where
  yes : AtMost M b U
  no : AtMost M b V
  yesSub : U ⊆ prod I P.carrier
  noSub : V ⊆ prod I P.carrier
  total : ∀ i ∈ I, ∀ p : P.Conditions, ∃ q : P.Conditions, P.le q p ∧ HitsAt P U V i q.val
  holds : ∀ {G : Set P.Conditions}, Generic P G → ∀ i ∈ I, ∀ p ∈ G,
    (pair i p.val ∈ U → i ∈ val P G σ) ∧ (pair i p.val ∈ V → i ∉ val P G σ)

def OutOf (P : InternalForcing M) (H i p : ZFSet.{u}) :=
  ¬∃ q ∈ M, pair q p ∈ P.orderCode ∧ pair i q ∈ H

include B in
theorem Entries.signed (e : Entries P I σ H) (v : StepBound M b c) (h : Chain P b)
    (u : Below M I b) : ∃ U V, SignedBank P I b σ U V := by
  have po := P.order_mem
  have m := e.mem
  let T := relation I P.carrier (OutOf P H)
  have tm : T ∈ M := B.rel e.bound P.carrier_mem (by unfold OutOf; internal_def)
  obtain ⟨τ,_,_,read⟩ := read_set P B.axioms e.bound tm
  have n : Entries P I τ T := by
    refine ⟨tm,e.bound,fun g i j => (read g i).trans (and_iff_right j),?_⟩
    intro i p q l k
    obtain ⟨a,_,t⟩ := rel_mem.mp k
    exact rel_mem.mpr ⟨a,q.property,fun ⟨r,g,w,y⟩ => t ⟨r,g,order_mid P w l,y⟩⟩
  obtain ⟨U,um,us,uk,uh,ut⟩ := e.antichains B v h u
  obtain ⟨V,vm,vs,vk,vh,vt⟩ := n.antichains B v h u
  refine ⟨U,V,⟨um,uk⟩,⟨vm,vk⟩,us,vs,?_,?_⟩
  · intro i l p
    by_cases w : OutOf P H i p.val
    · obtain ⟨q,k,r,a,d⟩ := vt i l p (rel_mem.mpr ⟨l,p.property,w⟩)
      exact ⟨r,a,_,q.property,d,.inr k⟩
    obtain ⟨p',_,a,t⟩ := Classical.byContradiction (fun f => w f)
    have j := (pair_mem_prod.mp (P.order_sub a)).1
    obtain ⟨q,k,r,l',d⟩ := ut i l ⟨p',j⟩ t
    exact ⟨r,order_mid P l' a,_,q.property,d,.inl k⟩
  intro G g i l p k
  refine ⟨fun a => (e.hit g _ l).mpr ⟨_,k,uh a⟩,?_⟩
  intro a t
  obtain ⟨q,y,d⟩ := (e.hit g _ l).mp t
  obtain ⟨r,_,s,z⟩ := g.directed k y
  exact (rel_mem.mp (vh a)).2.2 ⟨_,P.down P.carrier_mem r.property,s,e.down z d⟩

end IU1634.Internal
