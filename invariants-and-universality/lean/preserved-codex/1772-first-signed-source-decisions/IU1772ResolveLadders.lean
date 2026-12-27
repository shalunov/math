import IU1772ResolveRegular
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}


namespace Fusion
variable {d h l s Z I B₀ : ZFSet.{u}}

def High (t C : ZFSet.{u}) := ∀ x ∈ t, ∃ y ∈ C, x ∈ y

def Club (t C : ZFSet.{u}) :=
  C ⊆ t ∧ High t C ∧ ∀ z ∈ t, (∃ x, x ∈ z) →
    (∀ y ∈ z, ∃ w ∈ z, w ∈ C ∧ y ∈ w) → z ∈ C

theorem bounded_func (reg : Regular M t) (hi : I ∈ t) (fm : f ∈ M)
    (fn : IsFunc I t f) :
    ∃ z ∈ t, ∀ i ∈ I, ∀ y, pair i y ∈ f → y ∈ z := by
  by_contra! bad
  apply reg.2.2.2 _ hi
  refine ⟨_,fm,fn,?_⟩
  intro x hx
  obtain ⟨i,k,y,e,h⟩ := bad x hx
  have yt := (pair_mem_prod.mp (fn.1 e)).2
  exact ⟨i,k,y,yt,e,(reg.1.1.2.2 x hx y yt).elim Or.inr (fun v => .inl (v.resolve_right h))⟩

def Ascending (n f : ZFSet.{u}) := ∀ j ∈ n, ∀ i ∈ j, ∀ x y,
  pair i x ∈ f → pair j y ∈ f → x ∈ y

theorem ladder (W : Space M) (ht : t ∈ M) (reg : Regular M t) (nt : n ∈ t)
    (ha : a ∈ M) (sub : a ⊆ t) (co : High t a) :
    ∃ f ∈ M, IsFunc n t f ∧ Ascending n f ∧ ∀ i y, pair i y ∈ f → y ∈ a := by
  obtain ⟨Y,hy⟩ := W.power (W.prod ht ha)
  let f := ranks t a Y
  have o := reg.1.1
  have fm : f ∈ M := ranks_mem W ht ha hy.1
  have fs : f ⊆ prod t a := rel_sub
  have good : CorrectBefore a f t := ranks_correct o ((hy.2 _).mpr ⟨fm,fs⟩)
  have partfn (i) (_hi : i ∈ t) (prior : ∀ j ∈ i, ∃ x, pair j x ∈ f) :
      IsFunc i t (part i t f) := by
    refine ⟨fun _ e => (mem_inter.mp e).2,?_⟩
    intro j hj
    obtain ⟨w,fw⟩ := prior _ hj
    exact ⟨_,part_pair.mpr ⟨fw,hj,sub (pair_mem_prod.mp (fs fw)).2⟩,
      fun _ e => ranks_unique o sub good fs (part_pair.mp e).1 fw⟩
  have all (i) : i ∈ t → ∃ y, pair i y ∈ f := by
    induction i using ZFSet.inductionOn with
    | _ i ih =>
      intro hi
      have fn := partfn i hi (fun j k => ih j k (o.1 _ hi _ k))
      obtain ⟨z,hz,b⟩ := bounded_func reg hi (inter_mem W fm (W.prod (W.down ht hi) ht)) fn
      obtain ⟨y,ya,k⟩ := co z hz
      have up : AboveEarlier a f i y := fun j hj w wa e =>
        o.2.1 _ (sub ya) _ k _ (b _ hj _ (part_pair.mpr ⟨e,hj,sub wa⟩))
      obtain ⟨v,⟨_,⟨va,u⟩,l⟩,_⟩ := o.least (d := fun v => v ∈ a ∧ AboveEarlier a f i v)
        ⟨y,sub ya,ya,up⟩
      exact ⟨_,(good _ hi _ va).mpr ⟨u,fun w hw m h => l w hw ⟨m,h⟩⟩⟩
  refine ⟨_,inter_mem W fm (W.prod (W.down ht nt) ht),
    partfn n nt (fun _ j => all _ (o.1 _ nt _ j)),?_,
    fun _ _ k => (pair_mem_prod.mp (fs (part_pair.mp k).1)).2⟩
  intro j hj i ij x y k l
  have m := (part_pair.mp l).1
  exact ((good _ (o.1 _ nt _ hj) _ (pair_mem_prod.mp (fs m)).2).mp m).1 _ ij _
    (pair_mem_prod.mp (fs (part_pair.mp k).1)).2 (part_pair.mp k).1

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
