import ChainValues1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {R : InternalForcing M} {a b c t K L : ZFSet.{u}}

include B in
theorem Chain.preserve (r : Chain R a) (ha : a ∈ M) (v : StepBound M K L)
    (s : Below M a K) {G : Set R.Conditions} (g : Generic R G) : NoCollapse R G L := by
  intro i hi σ hs hn f
  have im := B.transitive v.mem hi
  obtain ⟨H,h⟩ := matrix_exists B R v.mem im hs
  have d : Reading R L i σ H := ⟨h,hs,hn,v.mem,im⟩
  obtain ⟨p,hp,sep⟩ := d.separate B g f.2
  let E := relation i L (ChoicesAt M R.carrier R.orderCode H p.val)
  have hh := h.mem
  have c₀ := R.carrier_mem
  have o := R.order_mem
  have pm := R.down c₀ p.property
  have em : E ∈ M := B.rel im v.mem (by unfold ChoicesAt Reports; internal_def)
  have a := v.base
  have l := (v.square B).rank v.mem (B.idBound v.mem)
  have rank := Ranked.mul B l (a.rank a.mem (B.idBound a.mem))
  have small := B.short v.next a.mem v.mem hi
  apply v.next.2.1.2 _ v.next.1
  refine a.union B v.mem im em rank small ?_ v.mem (fun _ e => e) ?_
  · intro y hy
    have ym := B.transitive im hy
    have m := possible_mem B R v.mem hh p ym
    exact ⟨_,m,fun _ e => (mem_sep.mp e).1,
      B.compose m a.mem (r.values B ha d p sep ym) s,
      fun _ e t => mem_sep.mpr ⟨e,(rel_mem.mp t).2.2⟩⟩
  intro x u
  obtain ⟨y,j,_⟩ := f.1.2 x u
  have e := (pair_mem_prod.mp (f.1.1 j)).2
  obtain ⟨q,hq,t⟩ := (d.read B g u e).mp j
  obtain ⟨z,_,w,b⟩ := g.directed hq hp
  exact ⟨y,e,rel_mem.mpr ⟨e,u,_,R.down c₀ z.property,z.property,b,
    _,B.space.pairing (B.transitive v.mem u) (B.transitive im e),rfl,
    d.down B (p := q) (q := z) w t⟩⟩

include B in
theorem first_chain (v : Levels M l a b c t) (D : FirstStages M a c t) :
    Chain D.full a := by
  have h := (v.steps B).2.2
  have u := h.square B
  have p := B.prep_rank v D.m2
  have q := u.rank D.reals.carrier_mem (h.cohen_size B D.add)
  have rank : Ranked M D.full.carrier := D.m3.carrier.symm ▸ Ranked.mul B p q
  refine ⟨rank,fun X m k => product_chain B D.m3 (v.steps B).1 D.m2 D.add
    (B.topRank v).1 ?_ (Ranked.subset B rank m k.1) k⟩
  exact u.rank (B.space.prod v.third.1 B.nat)
    (u.mul B v.third.1 B.nat (B.idBound v.third.1) (u.omega_le B))

include B in
theorem first_higher (v : Levels M l a b c t) (D : FirstStages M a c t)
    {G : Set D.full.Conditions} (g : Generic D.full G) :
    NoCollapse D.full G b ∧ NoCollapse D.full G c := by
  have d := first_chain B v D
  have s := v.steps B
  have sub : a ⊆ b := fun _ e => v.second.2.1.2.1.1.1 _ v.second.2.1.1 _ e
  exact ⟨d.preserve B v.first.1 s.2.1 (B.idBound v.first.1) g,
    d.preserve B v.first.1 s.2.2 (B.below_sub v.first.1 v.second.1 sub) g⟩

include B in
theorem first_arithmetic_complete (v : Levels M l a b c t) (D : FirstStages M a c t)
    {G : Set D.full.Conditions} (g : Generic D.full G) :
    let N := extension D.full G
    Next N omega a ∧ Next N a b ∧ Next N b c ∧ PowerSize N omega c :=
  (first_higher_remaining B v D g).mpr (first_higher B v D g)

end IU1634.Internal
