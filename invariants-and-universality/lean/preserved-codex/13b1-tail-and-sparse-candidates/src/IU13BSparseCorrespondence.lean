import IU13BSparseFactor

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

include B₀ in
theorem correspondence [Countable V.obj] (m : Mounted s₀ X Y U H)
    (l : Link s₀ g A₀ Y₀ ρ) :
    let K := s₀.world g
    let e := checkInclusion s₀.site (s₀.before g)
    let P' := internalOrder (tail_order e (cut_order s₀.it.orderOn s₀.right) v₀)
    (∀ {Z}, Generic (tripleOrder A₀) Z → Generic P' (Pull K Y₀ ρ Z)) ∧
    (∀ {J₀}, Generic P' J₀ → ∃! Z, Generic (tripleOrder A₀) Z ∧ Pull K Y₀ ρ Z = J₀) := by
  intro K e P'
  constructor
  · intro Z z
    have a := (samples s₀ g A₀ v₀ B₀ m l).transfer z
    rw [graph_carrier] at a
    exact a
  intro J₀ b
  have c := prior_cut s₀
  have o := ord_mem V.laws.omegaTwo_spec.1.1 s₀.next
  obtain ⟨F,u,k,rfl⟩ := Tail.reverse (cut_order s₀.it.orderOn s₀.right)
    (cut_projection s₀.it o s₀.right) s₀.here c (s₀.before g) e v₀ b
  obtain ⟨L₀,h,rfl⟩ := enlarge_filter s₀.it s₀.next s₀.right u
  have sub : V.sub a (V.succ a) := fun _ j => (V.mem_succ _ _).mpr (.inl j)
  obtain ⟨Z,y,_,j,_⟩ := rebase s₀ h m (s₀.before g) (k.trans (segment_twice s₀.left s₀.right sub)) A₀ v₀ l
  exact ⟨Z,⟨y,j⟩,fun _ b => separates s₀ g A₀ v₀ m l b.1 y (b.2.trans j.symm)⟩

end IU13B1.Sparse
