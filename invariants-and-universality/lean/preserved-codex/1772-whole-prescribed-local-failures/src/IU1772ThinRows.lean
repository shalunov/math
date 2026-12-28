import IU1772ThinValues
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
open IUActualGroundForcing ZFSet
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


def Bounds (t R x k : ZFSet.{u}) := ∀ y ∈ t, pair x y ∈ R → y ∈ k
def Bounded (t R : ZFSet.{u}) := ∀ x ∈ t, ∃ k ∈ t, Bounds t R x k
def Reflects (t R z : ZFSet.{u}) := ∀ i ∈ z, Bounds t R i z
def Limits (t R : ZFSet.{u}) :=
  ZFSet.sep (fun z => High z z ∧ (∃ x, x ∈ z) ∧ Reflects t R z) t

section
variable {α : Type (u+1)} {c : Env M α} {a b d l : α → ZFSet.{u}} (W : Space M)
include W
def boundTest (ht : Slot c a) (hr : Slot c b) (hx : Slot c d) (hk : Slot c l) :
    Test c (fun v => Bounds (a v) (b v) (d v) (l v)) :=
  Test.every W ht ((Test.edge W hx.up Slot.new hr.up).imp (Test.mem Slot.new hk.up))
end

theorem limits_mem (W : Space M) (ht : t ∈ M) (hr : R ∈ M) : Limits t R ∈ M := by
  have v := two ht hr
  refine sep_mem W ht v _ ?_
  apply ((Test.every W input (Test.someIn W input.up (Test.mem Slot.new.up Slot.new))).and
    ((Test.someIn W input (Test.eq Slot.new Slot.new)).and
      (Test.every W input (boundTest W (parameter v 0).up (parameter v 1).up Slot.new input.up)))).iff_of
  intro w _
  exact and_congr Iff.rfl (and_congr ⟨fun ⟨x,k,_⟩ => ⟨x,k⟩,fun ⟨x,k⟩ => ⟨x,k,rfl⟩⟩ Iff.rfl)

theorem limit_closed (o : OrdinalSet t) (zt : z ∈ t) (ne : ∃ x, x ∈ z)
    (h : ∀ x ∈ z, ∃ w ∈ z, w ∈ Limits t R ∧ x ∈ w) : z ∈ Limits t R := by
  refine mem_sep.mpr ⟨zt,?_,ne,?_⟩
  · intro x hx
    obtain ⟨w,k,_,l⟩ := h _ hx
    exact ⟨w,k,l⟩
  intro i k y l m
  obtain ⟨w,b,r,a⟩ := h _ k
  exact o.2.1 _ zt _ b _ ((mem_sep.mp r).2.2.2 _ a _ l m)

theorem selected_fn (W : Space M) (hm : I ∈ M) (ht : Indexed M t) (rm : R ∈ M)
    (all : ∀ i ∈ I, ∃ y ∈ t, pair i y ∈ R) :
    ∃ f ∈ M, IsFunc I t f ∧ ∀ i y, pair i y ∈ f → pair i y ∈ R := by
  obtain ⟨f,fm,one,sub,m⟩ := choose_relation W hm ht rm
  refine ⟨_,inter_mem W fm (W.prod hm ht.1),⟨fun _ k => (mem_inter.mp k).2,?_⟩,
    fun _ _ k => sub _ _ (mem_inter.mp k).1⟩
  intro i k
  obtain ⟨_,h,e⟩ := all i k
  obtain ⟨y,l,g⟩ := m _ k _ h e
  exact ⟨_,mem_inter.mpr ⟨g,pair_mem_prod.mpr ⟨k,l⟩⟩,fun _ h => one _ _ _ (mem_inter.mp h).1 g⟩

theorem high_index (W : Space M) (ht : t ∈ M) (rt : Regular M t)
    (nt : n ∈ t) (dn : D ∈ n) : Indexed M t := by
  refine ⟨ht,t,ht,⟨rt.1,?_⟩,identity_below W ht (fun _ k => k)⟩
  intro f
  obtain ⟨k,hk,l⟩ := f.2.1 ⟨n,nt,rfl⟩
  obtain ⟨s,m,e⟩ := larger W (W.down ht nt) nt dn ht rt hk
  rcases l.2.2 _ m with k|k
  · exact mem_asymm e k
  · subst s
    exact mem_asymm e e

theorem uniform (W : Space M) (ht : Indexed M t) (rt : Regular M t) (it : I ∈ t)
    (rm : R ∈ M) (b : Bounded t R) : ∃ k ∈ t, ∀ i ∈ I, Bounds t R i k := by
  have im := W.down ht.1 it
  have v := two ht.1 rm
  have m : pairSep (Bounds t R) I t ∈ M :=
    relation W im ht.1 v _ (boundTest W (parameter v 0).up.up (parameter v 1).up.up Slot.new.up Slot.new)
  have ex (i) (k : i ∈ I) : ∃ y ∈ t, pair i y ∈ pairSep (Bounds t R) I t := by
    obtain ⟨y,l,e⟩ := b _ (rt.1.1.1 _ it _ k)
    exact ⟨y,l,rel_pair.mpr ⟨k,l,e⟩⟩
  obtain ⟨f,fm,fn,r⟩ := selected_fn W im ht m ex
  obtain ⟨k,kt,s⟩ := bounded_func rt it fm fn
  refine ⟨k,kt,?_⟩
  intro i l x y g
  obtain ⟨z,e,_⟩ := fn.2 _ l
  exact rt.1.1.2.1 _ kt _ (s _ l _ e) _ ((rel_pair.mp (r _ _ e)).2.2 _ y g)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
end
