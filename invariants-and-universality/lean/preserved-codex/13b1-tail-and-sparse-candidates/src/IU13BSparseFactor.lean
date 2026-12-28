import IU13BSparseRebase

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d s t u v n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}


variable (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g)) (z₀ : Generic (tripleOrder A₀) (s₀.active g A₀))

open IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short


variable {Y₀ ρ : (s₀.world g).obj}
  (v₀ : Carrier (checkInclusion s₀.site (s₀.before g)) R a (segment V G Q) Y₀)
  (B₀ : Presentation (tripleOrder A₀))

theorem samples [Countable V.obj] (m : Mounted s₀ X Y U H) (l : Link s₀ g A₀ Y₀ ρ) :
    Samples (Cross.graph (tail_order _ (cut_order s₀.it.orderOn s₀.right) v₀)) B₀ ρ := by
  intro c i
  obtain ⟨p,u,r,k,j,h⟩ := place s₀ g A₀ m ((B₀.valid _).mp i)
  obtain ⟨F,z,eq,t⟩ := through s₀ g k
  obtain ⟨Z,a,b,_,x⟩ := rebase s₀ z m (s₀.before g) eq.symm A₀ v₀ l
  refine ⟨Z,a,h ▸ x p ⟨t,r⟩ u j,?_⟩
  rw [graph_carrier]
  exact b

variable {J₀ K₀ : Set (s₀.world g).obj}

include v₀ in
theorem separates (m : Mounted s₀ X Y U H) (l : Link s₀ g A₀ Y₀ ρ)
    (i : Generic (tripleOrder A₀) J₀) (j : Generic (tripleOrder A₀) K₀)
    (eq : Pull (s₀.world g) Y₀ ρ J₀ = Pull (s₀.world g) Y₀ ρ K₀) :
    J₀ = K₀ := by
  obtain ⟨N⟩ := triple_presentation A₀
  apply maximal_filter (graph_order N) (to_meets N i) (to_meets N j)
  intro c k
  obtain ⟨p,u,r,t,b,e⟩ := place s₀ g A₀ m (i.valid _ k)
  let y := checkInclusion s₀.site (s₀.before g)
  have h := (v₀ _).mpr ⟨p,⟨r,t.2⟩,rfl⟩
  have a : y.j p ∈ Pull (s₀.world g) Y₀ ρ J₀ := by
    refine ⟨h,c,k,(l _ h _ (i.valid _ k)).mpr ?_⟩
    intro w d
    obtain rfl := ((s₀.it.conditions _).mp t.1).1.2.1 _ _ _ d b
    rw [e]
    exact IU11121.Forcing.self (i.valid _ k)
  rw [eq] at a
  obtain ⟨_,v,w,x⟩ := a
  exact e ▸ j.weaker v w _ ((l _ h _ (j.valid _ w)).mp x u b)

end IU13B1.Sparse
