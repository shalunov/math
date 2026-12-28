import PreparationArithmetic1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {s K F x y i : ZFSet.{u}}

/- A common family of charts on the closed initial segments.
Including the endpoint handles repeated coordinates. -/
def Within (x y : ZFSet.{u}) := y ∈ x ∨ y = x
def Loc (M F x y i : ZFSet.{u}) := ∃ f ∈ M, pair x f ∈ F ∧ pair y i ∈ f

structure Charts (M s K F : ZFSet.{u}) : Prop where
  mem : F ∈ M
  low : s ∈ M
  high : K ∈ M
  ord : OrdinalSet K
  covers : ∀ x ∈ K, ∀ y ∈ K, Within x y → ∃ i ∈ s, Loc M F x y i
  range : ∀ {x y i}, Loc M F x y i → i ∈ s
  unique : ∀ {x y i j}, Loc M F x y i → Loc M F x y j → i = j
  reflect : ∀ {x y z i}, Loc M F x y i → Loc M F x z i → y = z

def IsChart (M K s x f : ZFSet.{u}) :=
  (∀ y ∈ M, y ∈ K → Within x y → ∃ i ∈ M, i ∈ s ∧ pair y i ∈ f) ∧
  (∀ y ∈ M, ∀ i ∈ M, ∀ j ∈ M, pair y i ∈ f → pair y j ∈ f → i = j) ∧
  (∀ y ∈ M, ∀ z ∈ M, ∀ i ∈ M, pair y i ∈ f → pair z i ∈ f → y = z)

include B in
theorem StepBound.charts (h : StepBound M s K) : ∃ F, Charts M s K F := by
  have k := h.square B
  have d := h.base
  have rank := Ranked.mul B (k.rank k.mem (B.idBound k.mem)) (d.rank d.mem (B.idBound d.mem))
  obtain ⟨V,v⟩ := B.space.power rank.1
  have sk := d.mem
  have hm := k.mem
  have r : relation K V (IsChart M K s) ∈ M := B.rel hm v.1
    (by unfold IsChart Within; internal_def)
  have o := k.inf.1.1
  obtain ⟨F,m,t,l⟩ := Ranked.pick B (Ranked.power B rank v) hm r (by
    intro x u
    have wk : omega ∈ K := by
      by_cases z : omega = s
      · exact z.symm ▸ h.next.1
      have missing : ∃ y ∈ s, y ∉ omega := by
        by_contra a
        exact z (ZFSet.ext fun y => ⟨fun e => d.nat e,fun e => Classical.byContradiction
          (fun b => a ⟨y,e,b⟩)⟩)
      obtain ⟨y,yc,yn,least⟩ := (d.inf.1.1.least missing).exists
      have eq : omega = y := ZFSet.ext fun r => ⟨fun e =>
        (d.inf.1.1.2.2 r (d.nat e) y yc).resolve_right (fun a =>
          yn (a.elim (fun l => l ▸ e) (fun l => B.natInfinite.1.1.1 _ e _ l))),
        fun e => Classical.byContradiction (least _ e)⟩
      exact eq.symm ▸ o.1 _ h.next.1 _ yc
    have succ := (cardinal_closed B.space hm wk k.inf.1).2 x u
    obtain ⟨f,fm,j⟩ := B.short h.next sk hm succ
    have fm' : f ∈ V := (v.2 _).mpr ⟨fm,by
      intro z p
      obtain ⟨y,a,i,b,rfl⟩ := mem_prod.mp (j.1.1 p)
      exact pair_mem_prod.mpr ⟨o.1 _ succ _ a,b⟩⟩
    refine ⟨f,fm',rel_mem.mpr ⟨u,fm',?_,fun _ _ _ _ _ _ => func_single j.1,
      fun _ _ _ _ _ _ => j.2 _ _ _⟩⟩
    intro y _ _ e
    obtain ⟨i,p,_⟩ := j.1.2 y (mem_insert_iff.mpr e.symm)
    have a := (pair_mem_prod.mp (j.1.1 p)).2
    exact ⟨_,B.transitive sk a,a,p⟩)
  have typed {x y i f} (p : pair x f ∈ F) (q : pair y i ∈ f) : y ∈ K ∧ i ∈ s :=
    pair_mem_prod.mp (((v.2 _).mp (pair_mem_prod.mp (t.1 p)).2).2 q)
  refine ⟨F,m,sk,hm,o,?_,?_,?_,?_⟩
  · intro x u y a b
    obtain ⟨f,p,_⟩ := t.2 x u
    obtain ⟨_,c,j⟩ := rel_mem.mp (l p)
    obtain ⟨i,_,z,e⟩ := j.1 y (B.transitive hm a) a b
    exact ⟨i,z,_,B.transitive v.1 c,p,e⟩
  · rintro x y i ⟨_,_,p,q⟩
    exact (typed p q).2
  · rintro x y i j ⟨_,_,p,q⟩ ⟨_,_,p',q'⟩
    rw [func_single t p' p] at q'
    exact (rel_mem.mp (l p)).2.2.2.1 y (B.transitive hm (typed p q).1)
      i (B.transitive sk (typed p q).2) j (B.transitive sk (typed p q').2) q q'
  rintro x y z i ⟨_,_,p,q⟩ ⟨_,_,p',q'⟩
  rw [func_single t p' p] at q'
  exact (rel_mem.mp (l p)).2.2.2.2 y (B.transitive hm (typed p q).1)
    z (B.transitive hm (typed p q').1) i (B.transitive sk (typed p q).2) q q'

end IU1634.Internal
