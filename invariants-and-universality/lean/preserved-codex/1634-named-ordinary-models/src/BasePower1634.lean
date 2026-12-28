import BaseTrace1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t H W : ZFSet.{u}} {P : Plain M a b c}
    (v : Levels M l a b c t) {G : Set P.locked.Conditions}
    (g : Generic P.locked G)

def SeparatingWords (a c H W : ZFSet.{u}) :=
  (∀ i ∈ c, ∃ j ∈ c, pair i j ∈ H) ∧
    ∀ i k j l, pair i j ∈ H → pair k l ∈ H → j ∈ c → l ∈ c → i ≠ k →
      ∃ x ∈ a, pair j x ∈ W ∧ pair l x ∉ W

def ManySubsets (N a c : ZFSet.{u}) :=
  ∃ H ∈ N, ∃ W ∈ N, H ⊆ prod c c ∧ W ⊆ prod c a ∧ SeparatingWords a c H W

include B v g in
theorem locked_many : ManySubsets (extension P.locked G) a c := by
  let p : P.add.Conditions := ⟨_,P.reals.blank omega_closed (B.transitive B.nat omega_zero)⟩
  obtain ⟨F,fm,f⟩ := ((v.steps B).2.2.square B).bound
  have cm := v.third.1
  have am := v.first.1
  have cc := B.space.prod cm cm
  have ca := B.space.prod cm am
  have pm := P.full.carrier_mem
  let L := relation (prod c c) P.full.carrier (Recruit M a c F)
  have lm : L ∈ M := B.rel cc pm (by unfold Recruit RowPool CoversTop Pieces; internal_def; exact (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old More.new)))))))))))
  let V := relation (prod c a) P.full.carrier (fun z p =>
    ∃ i ∈ M, ∃ x ∈ M, z = pair i x ∧ ThinHas M p i x)
  have vm : V ∈ M := B.rel ca pm (by unfold ThinHas Pieces; internal_def; exact (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old More.new)))))))))))
  obtain ⟨H,hm,s,h⟩ := base_trace B g p cc lm
  obtain ⟨W,wm,t,k⟩ := base_trace B g p ca vm
  have witness {i x} (e : pair i x ∈ H) :
      RowPool M c F i x ∧ ∃ q ∈ G, CoversTop M a (P.last.pack p q).val x := by
    obtain ⟨q,r,y⟩ := (h _ (s e)).mp e
    obtain ⟨_,_,_,_,_,_,z,i,l⟩ := rel_mem.mp y
    obtain ⟨rfl,rfl⟩ := pair_inj.mp z
    exact ⟨i,q,r,l⟩
  have thin {i x} (a₀ : i ∈ c) (b : x ∈ a) :
      pair i x ∈ W ↔ ∃ q ∈ G, ThinHas M (P.last.pack p q).val i x := by
    have y := pair_mem_prod.mpr ⟨a₀,b⟩
    rw [k _ y]
    constructor
    · rintro ⟨q,r,e⟩
      obtain ⟨_,_,_,_,_,_,z,t⟩ := rel_mem.mp e
      obtain ⟨rfl,rfl⟩ := pair_inj.mp z
      exact ⟨q,r,t⟩
    exact fun ⟨q,r,e⟩ => ⟨q,r,rel_mem.mpr ⟨y,(P.last.pack p q).property,_,
      B.transitive cm a₀,_,B.transitive am b,rfl,e⟩⟩
  refine ⟨_,hm,_,wm,s,t,?_,?_⟩
  · intro i u
    obtain ⟨x,j,r,q,w,d⟩ := base_cover B v g p fm f u
    have m := pair_mem_prod.mpr ⟨u,j⟩
    exact ⟨_,j,(h _ m).mpr ⟨_,w,rel_mem.mpr ⟨m,(P.last.pack p q).property,
      _,B.transitive cm u,_,B.transitive cm j,rfl,r,d⟩⟩⟩
  intro i j x y e l u w ne
  obtain ⟨⟨_,_,_,_,_,rfl,b⟩,cov⟩ := witness e
  obtain ⟨_,_,_,_,_,rfl,z⟩ := (witness l).1
  have n : x ≠ y := fun eq => ne (pair_inj.mp (f.2 _ _ _ b (eq.symm ▸ z))).1
  obtain ⟨_,m,t,v⟩ := base_separation B v g p u w n cov
  exact ⟨_,m,(thin u m).mpr t,fun e => v ((thin w m).mp e)⟩

end IU1634.Internal
