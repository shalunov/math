import Hosts1795

/-! Use the least suitable basic open at each coordinate. This is
internal choice on the presented ordinal, including for non-ground x. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V : SetObj.{u}}
variable {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}} {p q : A → Prop}
variable {O K Rl : S.{u}}
variable {h a b t s i j w r : A → S.{u}} 

variable {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] {r' : S.{u} → S.{u} → Prop}

def leastAt (K : S.{u}) (r : S.{u} → S.{u} → Prop) (x y : S.{u}) :=
  r x y ∧ ∀ z ∈ K, z ∈ y → ¬r x z

theorem leastGraph (c : Frame V m) (k : K ∈ V) (ord : PresentedOrdinal K ι)
    (o : O ∈ V) (d : Relation c r') (total : ∀ i ∈ O, ∃ b ∈ K, r' i b) :
    ∃ t ∈ V, Graph O K t (leastAt K r') := by
  have l : Relation c (leastAt K r') := fun x y => (d x y).and
    ((con c k).all (((var c).mem y.wk).imp (d x.wk (var c)).neg))
  obtain ⟨v,mem,lt,_⟩ := ord
  have mv (a : ι) := (mem _).mpr ⟨a,PSet.Equiv.refl _⟩
  apply l.graph o k
  intro i hi
  obtain ⟨b,hb,u⟩ := total i hi
  obtain ⟨a,ea⟩ := (mem _).mp hb
  let Z : Set ι := {x | r' i (v x)}
  have ne : Z.Nonempty := ⟨a,(d.congr (c.down o hi) (c.down k hb) (.refl _) ea).mp u⟩
  let g := wellFounded_lt.min Z ne
  constructor
  · refine ⟨v g,mv _,wellFounded_lt.min_mem Z ne,fun z hz h r => ?_⟩
    obtain ⟨j,hj,ej⟩ := (lt _ _).mp h
    exact wellFounded_lt.not_lt_min Z ((d.congr (c.down o hi) (c.down k hz) (.refl _) ej).mp r) hj
  · intro x hx y hy rx ry
    obtain ⟨p,ep⟩ := (mem _).mp hx
    obtain ⟨q,eq⟩ := (mem _).mp hy
    rcases lt_trichotomy p q with h | h | h
    · exact (ry.2 x hx ((PSet.Mem.congr_right eq).mpr ((lt _ _).mpr ⟨_,h,ep⟩)) rx.1).elim
    · subst q
      exact ep.trans eq.symm
    exact (rx.2 y hy ((PSet.Mem.congr_right ep).mpr ((lt _ _).mpr ⟨_,h,eq⟩)) ry.1).elim

theorem Coding.chooseStream (C : Coding V O K Rl) (c : Frame V m) (ord : PresentedOrdinal K ι)
    (d : Relation c r') (total : ∀ i ∈ O, ∃ b ∈ K, r' i b) :
    ∃ t ∈ C.streams, ∀ i ∈ O, ∃ b ∈ K, pairSet i b ∈ t ∧ r' i b := by
  obtain ⟨t,ht,h,g⟩ := leastGraph c C.kappa ord C.omega d total
  refine ⟨t,(C.funs _ ht).mpr h,fun i hi => ?_⟩
  obtain ⟨b,hb,e⟩ := (h.2 _ hi).1
  exact ⟨_,hb,e,((g _ hi _ hb).mp e).1⟩

namespace Hosts
variable (H : Hosts V) (C : Coding V O K Rl)
  {host key seq point other token : S.{u}}

/-- Basis refinement for the translated identity neighborhoods at x.
It does not quantify over a simultaneous sequence of basic opens. -/
def refines (K host x : S.{u}) :=
  ∀ j ∈ K, (∃ y ∈ H.pool, H.pt host y ∧ H.one host y ∧ H.basic host j y) →
    ∃ b ∈ K, H.basic host b x ∧
      ∀ y ∈ H.pool, H.pt host y → H.basic host b y → H.near host j x y

theorem representsExists (c : Frame V m) (ord : PresentedOrdinal K ι) (hh : host ∈ V)
    (hj : key ∈ K) (hs : seq ∈ C.streams) (ht : H.test O K host key seq)
    (cancel : ∀ e ∈ H.pool, H.one host e → ∀ z ∈ H.pool, H.pt host z → H.mul host e z e → z.Equiv e)
    (hx : point ∈ H.pool) (hp : H.pt host point) (hr : H.refines K host point) :
    ∃ l ∈ K, H.represents C host seq point key l := by
  have d : Relation c (H.pick K host seq point) := fun u v =>
    H.pickD C (con c hh) (con c (c.down C.streamsIn hs)) (con c (c.down H.poolIn hx)) u v
  have tot (i) (hi : i ∈ O) : ∃ b ∈ K, H.pick K host seq point i b := by
    obtain ⟨e,he,pe,oe,_,h⟩ := ht
    obtain ⟨j,hj',ij,z,hz,pz,bz,ez⟩ := h _ hi
    have be : H.basic host j e := by
      exact (PSet.Mem.congr_left (pairSet_congr (.refl _) (cancel _ he oe _ hz pz ez))).mp bz
    obtain ⟨b,hb,bb,u⟩ := hr j hj' ⟨e,he,pe,oe,be⟩
    exact ⟨b,hb,bb,j,hj',ij,u⟩
  obtain ⟨t,hm,ht'⟩ := C.chooseStream c ord d tot
  obtain ⟨l,hl,eq⟩ := C.hasLabel c hj hm
  exact ⟨l,hl,hp,t,hm,ht',eq⟩

theorem sameTarget (c : Frame V m) (hy : other ∈ H.pool)
    (hj : key ∈ K) (hl : token ∈ K)
    (h : H.represents C host seq point key token)
    (k : H.represents C host seq other key token) :
    H.close O K host seq point other := by
  obtain ⟨_,t,ht,p,u⟩ := h
  obtain ⟨po,t',ht',q,v⟩ := k
  have e := (C.recoverLabel c hj hj ht ht' hl u v).2
  have f := (C.funs _ (c.down C.streamsIn ht')).mp ht'
  intro i hi
  obtain ⟨b,hb,ib,_,j,hj',ij,r⟩ := p i hi
  obtain ⟨b',hb',ib',a,_⟩ := q i hi
  have eb := (f.2 i hi).2 b' hb' b hb ib' ((PSet.Mem.congr_right e).mp ib)
  exact ⟨_,hj',ij,r other hy po ((PSet.Mem.congr_left
    (pairSet_congr (pairSet_congr (.refl _) eb) (.refl _))).mp a)⟩

end Hosts

end IU1795.Ordinary
end
