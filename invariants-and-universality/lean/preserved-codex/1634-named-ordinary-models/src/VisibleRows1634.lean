import RecordMerge1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {P : InternalForcing M} {X T K L : ZFSet.{u}} (B : Ground M l)
def HomogeneousWidth (P : InternalForcing M) (X K T L : ZFSet.{u}) :=
  ∀ k ∈ K, ∃ n : ℕ, ∀ p : P.Conditions, ∀ S : Set ZFSet.{u}, S.Finite →
    (∀ z ∈ S, z ∈ X ∧ pair k z ∈ T ∧ pair p.val z ∈ L) → S.ncard ≤ n

structure LocalVis (P : InternalForcing M) (X K T L : ZFSet.{u}) : Prop where
  space : Ranked M X
  keys : AtMost M omega K
  test : T ∈ M
  vis : L ∈ M
  all : ∀ z ∈ X, ∃ k ∈ K, pair k z ∈ T
  mono : ∀ {p q : P.Conditions}, P.le q p → ∀ z ∈ X, pair p.val z ∈ L → pair q.val z ∈ L
  width : HomogeneousWidth P X K T L

def FrozenAt (M C O X T L k p : ZFSet.{u}) :=
  ∀ q ∈ M, q ∈ C → pair q p ∈ O →
    ∀ z ∈ M, z ∈ X → pair k z ∈ T → pair q z ∈ L → pair p z ∈ L

variable (h : LocalVis P X K T L)
include h

theorem LocalVis.frozen {k} (a : k ∈ K) (p : P.Conditions) :
    ∃ u : P.Conditions, P.le u p ∧ FrozenAt M P.carrier P.orderCode X T L k u.val := by
  obtain ⟨n,w⟩ := h.width k a
  by_contra bad
  have more (i : ℕ) : ∃ u : P.Conditions, P.le u p ∧
      ∃ S : Set ZFSet.{u}, S.Finite ∧ S.ncard = i ∧
        ∀ z ∈ S, z ∈ X ∧ pair k z ∈ T ∧ pair u.val z ∈ L := by
    induction i with
    | zero => exact ⟨p,P.refl _,∅,Set.finite_empty,Set.ncard_empty _,fun _ t => t.elim⟩
    | succ i ih =>
      obtain ⟨q,m,S,b,c,d⟩ := ih
      have u : ¬ FrozenAt M P.carrier P.orderCode X T L k q.val := fun t => bad ⟨q,m,t⟩
      unfold FrozenAt at u
      push Not at u
      obtain ⟨r,_,j,l,z,_,v,e,f,g⟩ := u
      have y : z ∉ S := fun t => g (d z t).2.2
      let x : P.Conditions := ⟨r,j⟩
      refine ⟨x,P.trans (p := x) (q := q) (r := p) l m,insert z S,b.insert _,
        (Set.ncard_insert_of_notMem y b).trans (congrArg Nat.succ c),?_⟩
      intro z' t
      rcases Set.mem_insert_iff.mp t with rfl|t
      · exact ⟨v,e,f⟩
      have s := d z' t
      exact ⟨s.1,s.2.1,h.mono (p := q) (q := x) l _ s.1 s.2.2⟩
  obtain ⟨q,_,S,b,c,d⟩ := more (n+1)
  exact (Nat.not_succ_le_self n) (c.ge.trans (w q S b d))

include B in
theorem LocalVis.fix_all (d : ClosedIn P) {G : Set P.Conditions} (g : Generic P G) :
    ∃ p ∈ G, ∀ k ∈ K, FrozenAt M P.carrier P.orderCode X T L k p.val := by
  have m := h.space.1
  have a := h.test
  have b := h.vis
  have o := P.order_mem
  have c := P.carrier_mem
  let D := relation K P.carrier (FrozenAt M P.carrier P.orderCode X T L)
  have dm : D ∈ M := B.rel h.keys.1 c (by unfold FrozenAt; internal_def)
  obtain ⟨p,u⟩ := g.nonempty
  obtain ⟨r,i,_,e⟩ := d.meet B h.keys.1 h.keys.2 dm g p u (by
    intro k j q _
    obtain ⟨y,v,l⟩ := h.frozen j q
    exact ⟨y,v,rel_mem.mpr ⟨j,y.property,l⟩⟩) (by
      intro k j x y l q
      refine rel_mem.mpr ⟨j,y.property,?_⟩
      intro t tm tc s z zm zx a b
      exact h.mono l z zx ((rel_mem.mp q).2.2 t tm tc
        (P.trans (p := ⟨t,tc⟩) (q := y) (r := x) s l) z zm zx a b))
  exact ⟨r,i,fun _ j => (rel_mem.mp (e _ j)).2.2⟩


include B in
theorem LocalVis.capture (d : ClosedIn P) {G : Set P.Conditions} (g : Generic P G) :
    ∃ p ∈ G, ∃ Y, AtMost M omega Y ∧ Y ⊆ X ∧
      (∀ z ∈ Y, pair p.val z ∈ L) ∧ ∀ q ∈ G, ∀ z ∈ X, pair q.val z ∈ L → z ∈ Y := by
  obtain ⟨p,t,a⟩ := h.fix_all B d g
  have pm := P.down P.carrier_mem p.property
  have lm := h.vis
  have tm := h.test
  let Y := ZFSet.sep (fun z => pair p.val z ∈ L) X
  have ym : Y ∈ M := B.sep h.space.1 (by internal_def)
  have sub : Y ⊆ X := fun _ v => (mem_sep.mp v).1
  let U := relation K X (fun k z => z ∈ Y ∧ pair k z ∈ T)
  have um : U ∈ M := B.rel h.keys.1 h.space.1 (by internal_def)
  have o := B.omega_square
  refine ⟨p,t,Y,⟨ym,o.union B h.space.1 h.keys.1 um
    (Ranked.mul B h.space (o.rank B.nat (B.idBound B.nat))) h.keys.2 ?_ ym sub ?_⟩,sub,
    fun _ v => (mem_sep.mp v).2,?_⟩
  · intro k j
    have km := B.transitive h.keys.1 j
    let F := ZFSet.sep (fun z => pair k z ∈ T) Y
    have fm : F ∈ M := B.sep ym (by internal_def)
    refine ⟨_,fm,fun _ u => sub (mem_sep.mp u).1,B.finite_bound fm ?_,
      fun _ _ z => mem_sep.mpr (rel_mem.mp z).2.2⟩
    by_contra bad
    obtain ⟨n,w⟩ := h.width _ j
    obtain ⟨S,r,e⟩ := (show (F : Set ZFSet.{u}).Infinite from bad).exists_subset_ncard_eq (n+1)
    refine Nat.not_succ_le_self n (e.2.ge.trans (w p S e.1 ?_))
    intro z i
    obtain ⟨l,u⟩ := mem_sep.mp (r i)
    exact ⟨sub l,u,(mem_sep.mp l).2⟩
  · intro z i
    obtain ⟨k,j,l⟩ := h.all _ (sub i)
    exact ⟨_,j,rel_mem.mpr ⟨j,sub i,i,l⟩⟩
  intro q m z zx u
  obtain ⟨k,j,l⟩ := h.all _ zx
  obtain ⟨r,_,rp,rq⟩ := g.directed t m
  exact mem_sep.mpr ⟨zx,a k j _ (P.down P.carrier_mem r.property) r.property rp _
    (B.transitive h.space.1 zx) zx l (h.mono rq z zx u)⟩

end IU1634.Internal
