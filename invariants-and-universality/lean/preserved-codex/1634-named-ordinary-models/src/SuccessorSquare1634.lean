import GroundBounds1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {X Y s K : ZFSet.{u}}

def DistinctRows (X s F : ZFSet.{u}) :=
  ∀ x ∈ X, ∀ y ∈ X, (∀ z ∈ s, pair x z ∈ F ↔ pair y z ∈ F) → x = y

include B in
theorem StepBound.labels (h : StepBound M s K) (hx : X ∈ M) (k : Below M X K) :
    ∃ T ∈ M, DistinctRows X s T := by
  obtain ⟨D,hd,z,F,hf,f,o⟩ := h.power
  obtain ⟨G,hg,g⟩ := k
  let d := fun x i => ∃ y ∈ M, ∃ r ∈ M, pair x y ∈ G ∧ pair r y ∈ F ∧ i ∈ r
  let T := relation X s d
  have m : T ∈ M := B.rel hx h.base.mem (by unfold d; internal_def)
  have get (x) (u : x ∈ X) :
      ∃ y r, pair x y ∈ G ∧ pair r y ∈ F ∧ ∀ i, i ∈ r ↔ i ∈ s ∧ pair x i ∈ T := by
    obtain ⟨y,p,_⟩ := g.1.2 x u
    have yc := (pair_mem_prod.mp (g.1.1 p)).2
    obtain ⟨r,rc,q⟩ := o _ yc
    have rm := B.transitive hd rc
    refine ⟨y,r,p,q,fun i => ⟨fun a => ?_,?_⟩⟩
    · have t := (z _ rm).mp rc _ a
      exact ⟨t,rel_mem.mpr ⟨u,t,_,B.transitive h.mem yc,_,rm,p,q,a⟩⟩
    rintro ⟨_,a⟩
    obtain ⟨_,_,_,_,_,_,p',q',b⟩ := rel_mem.mp a
    rw [func_single g.1 p' p] at q'
    exact f.2 _ _ _ q' q ▸ b
  refine ⟨T,m,fun x u y v e => ?_⟩
  obtain ⟨a,i,p,q,l⟩ := get _ u
  obtain ⟨b,j,p',q',l'⟩ := get _ v
  have eq : i = j := ZFSet.ext fun t => by
    rw [l,l']
    exact and_congr_right (e t)
  subst j
  rw [func_single f.1 q' q] at p'
  exact g.2 _ _ _ p p'

def TwoRows (M s T Z w : ZFSet.{u}) :=
  ∃ x ∈ M, ∃ y ∈ M, w = pair x y ∧
    ∀ i ∈ M, i ∈ s → (pair ∅ i ∈ Z ↔ pair x i ∈ T) ∧ (pair one i ∈ Z ↔ pair y i ∈ T)

include B in
theorem StepBound.square (h : StepBound M s K) : Square M K := by
  have sm := h.base.mem
  have hm := h.mem
  have a := h.base.nat omega_zero
  have b : one.{u} ∈ s := h.base.nat (number_mem 1)
  have am := B.transitive sm a
  have bm := B.transitive sm b
  have gm := B.space.prod sm sm
  obtain ⟨T,ht,sep⟩ := h.labels B hm (B.idBound hm)
  obtain ⟨V,v⟩ := B.space.power gm
  have x := B.space.prod hm hm
  have m : relation V (prod K K) (TwoRows M s T) ∈ M :=
    B.rel v.1 x (by unfold TwoRows; internal_def)
  refine ⟨hm,infinite_up h.base.inf h.next,
    fun _ i => h.next.2.1.1.1 _ h.next.1 _ (h.base.nat i),
    h.pack B x gm h.base.bound v m ?_ ?_⟩
  · intro w hw
    obtain ⟨x,i,y,j,rfl⟩ := mem_prod.mp hw
    have xm := B.transitive hm i
    have ym := B.transitive hm j
    let d := fun n z => (n = ∅ ∧ pair x z ∈ T) ∨ (n = one ∧ pair y z ∈ T)
    have u : relation s s d ∈ M := B.rel sm sm (by unfold d; internal_def)
    refine ⟨_,(v.2 _).mpr ⟨u,fun _ h => (mem_sep.mp h).1⟩,x,xm,y,ym,rfl,fun z _ k => ?_⟩
    simp only [rel_mem,d,a,b,k,zero_ne_one,Ne.symm zero_ne_one,true_and,false_and,
      or_false,false_or,and_self]
  intro Z _ w u w' v r t
  obtain ⟨x,_,y,_,rfl,e⟩ := r
  obtain ⟨x',_,y',_,rfl,e'⟩ := t
  obtain ⟨i,j⟩ := pair_mem_prod.mp u
  obtain ⟨i',j'⟩ := pair_mem_prod.mp v
  exact pair_inj.mpr ⟨sep _ i _ i' (fun z k =>
    (e z (B.transitive sm k) k).1.symm.trans (e' z (B.transitive sm k) k).1),
    sep _ j _ j' (fun z k =>
    (e z (B.transitive sm k) k).2.symm.trans (e' z (B.transitive sm k) k).2)⟩

end IU1634.Internal
