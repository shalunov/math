import IU13BSparseRoster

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


theorem place (m : Mounted s₀ X Y U H)
    {c : (s₀.world g).obj} (j : Triple A₀ c) :
    ∃ p u, V.mem p R ∧ Viable V P a (segment V G Q) p ∧
      V.atPair p a u ∧ (s₀.before g).name u = c := by
  obtain ⟨_,_,_,tab,_⟩ := m.evaluated g A₀
  obtain ⟨v,k,e⟩ := tab.full _ j
  obtain ⟨x,h⟩ := (s₀.before g).nonempty
  have t := ((s₀.left _).mp h.2)
  have h' : x ∈ segment V G R := ⟨h.1,(s₀.right _).mpr
    ⟨t.1,fun _ i => (V.mem_succ _ _).mpr (.inl (t.2 _ i))⟩⟩
  obtain ⟨q,y,b,_,i,l,_,d⟩ := s₀.supply g h' (earlier_prefix s₀.it t.1 t.2) h k
    (fun _ u => (not_self V a (t.2 _ ⟨_,u⟩)).elim)
  exact ⟨q,v,b,⟨((s₀.right _).mp b).1,y,l,i⟩,d,e⟩

include A₀ in
theorem place_first (m : Mounted s₀ X Y U H)
    {c : (s₀.world g).obj} (j : Valid (s₀.world g) c) :
    let K := s₀.world g
    ∃ p u, V.mem p R ∧ Viable V P a (segment V G Q) p ∧
      V.atPair p a u ∧ (s₀.before g).name u = K.ordered c (K.ordered K.empty K.empty) :=
  place s₀ g A₀ m ((triple_iff A₀ _ _ _).mpr
    ⟨j,empty_stock A₀,fun x h => ((s₀.world g).laws.empty_spec x h).elim⟩)

end IU13B1.Sparse
