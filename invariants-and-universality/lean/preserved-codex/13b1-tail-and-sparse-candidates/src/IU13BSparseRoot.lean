import IU13BSparseStart

namespace IU13B1.Sparse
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
variable {M : ZFCModel.{0}} {w : Stock V} {w' : Stock M}


variable (s : Cross.Stage V P L T D Q R V.empty)
variable (m : Mounted s X Y U H) {Z' : Set V.obj}

include m in
theorem root_run [Countable V.obj] (z : Generic (tripleOrder w) Z') :
    ∃ F, Generic (internalOrder s.it.orderOn) F ∧ Starts V Q R F Z' := by
  obtain ⟨G,g,_⟩ := generate (internalOrder s.it.orderOn) (p := V.empty) (blank s.it)
  let e := checkInclusion s.site (s.before g)
  obtain ⟨A⟩ := stock_exists (s.world g)
  obtain ⟨B⟩ := triple_presentation A
  obtain ⟨val,onto⟩ := root_name s g
  obtain ⟨Y₀,v⟩ := quotient_set e R Q V.empty (filter_mem s.site (s.before g))
    (fun _ h => (s.before g).valid _ h)
  obtain ⟨ρ,l⟩ := link_exists s g A v B
  have y := onto_generic e onto A z
  have u := (correspondence s g A v B m l).1 y
  obtain ⟨J₀,h,_,eq⟩ := Tail.reverse (cut_order s.it.orderOn s.right)
    (cut_projection s.it (ord_mem V.laws.omegaTwo_spec.1.1 s.next) s.right)
    s.here (prior_cut s) (s.before g) e v u
  obtain ⟨F,b,rfl⟩ := enlarge_filter s.it s.next s.right h
  refine ⟨F,b,?_⟩
  intro p i
  have j := (v _).mpr ⟨p,root_viable s g i,rfl⟩
  constructor
  · intro h₀ r k
    have a : e.j p ∈ Pull (s.world g) Y₀ ρ (projected e Z') := by
      rw [eq]
      exact ⟨p,⟨h₀,i⟩,rfl⟩
    obtain ⟨_,c,hc,q⟩ := a
    have o := y.weaker c hc _ ((l p j c (y.valid _ hc)).mp q r k)
    obtain ⟨x,t,d⟩ := o
    exact (e.inj _ _ (d.trans (val r).symm)) ▸ t
  intro h₀
  have a : e.j p ∈ Pull (s.world g) Y₀ ρ (projected e Z') := by
    refine ⟨j,?_⟩
    by_cases b : ∃ u, V.atPair p V.empty u
    · obtain ⟨u,r⟩ := b
      have t : (s.before g).name u ∈ projected e Z' := ⟨_,h₀ u r,val u⟩
      refine ⟨_,t,(l p j _ (y.valid _ t)).mpr ?_⟩
      intro v k
      obtain rfl := ((s.it.conditions _).mp ((s.right _).mp i).1).1.2.1 _ _ _ k r
      exact IU11121.Forcing.self (y.valid _ t)
    obtain ⟨c,t⟩ := y.nonempty
    exact ⟨_,t,(l p j _ (y.valid _ t)).mpr (fun _ k => (b ⟨_,k⟩).elim)⟩
  rw [eq] at a
  obtain ⟨q,k,d⟩ := a
  exact (e.inj _ _ d) ▸ k.1

end IU13B1.Sparse
