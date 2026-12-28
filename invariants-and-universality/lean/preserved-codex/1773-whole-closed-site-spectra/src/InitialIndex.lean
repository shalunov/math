import JointSection

/-! Take the initial segment of the same enumeration below a cut and compare its cardinal in M. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4500000
noncomputable section
universe u
namespace ClosedSites.Shared
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Model
open scoped Classical
variable {M D L V S T E J a b i j k r x y z f g X Y n t I U F R : ZFSet.{u}} {δ : Ordinal.{u}}
open MixedBV.Ground.Relative.Native MixedBV.Ground.Relative.Native.Signed
open MixedBV.Ground.Relative.Native.Signed.Fusion
open Ordinal Order
local notation "Ω" => ord ω
variable {α β : Ordinal.{u}}


variable {N : ZFSet.{u}}

theorem index_transfer (W : Space M) (inc : M ⊆ N) (h : Preserves M N)
    (hl : L ∈ M) (ix : IndexData M L a b) : IndexData N L a b := by
  obtain ⟨al,bl,oa,ib,⟨f,fm,e⟩,g,gm,inj,full,mono⟩ := ix
  refine ⟨al,bl,oa,(h.1 _ (W.down hl bl)).mp ib,⟨f,inc fm,e⟩,g,inc gm,inj,?_,mono⟩
  intro t tl
  rw [← full _ tl,Relative.Infinite,Relative.Infinite,h.1 t (W.down hl tl)]

theorem smaller_index (W : Space M) (hl : L ∈ M) (ix : IndexData M L a b)
    (rm : r ∈ M) (ir : Initial M r) (sub : r ⊆ L) (br : b ∈ r) :
    ∃ i j, IndexData M r i j ∧ i ⊆ a ∧ j ⊆ b := by
  obtain ⟨al,bl,oa,ib,size,g,gm,inj,full,mono⟩ := ix
  have am := W.down hl al
  have bm := W.down hl bl
  have v := two rm gm
  obtain ⟨i,im,h⟩ := select W am v (Test.someIn W (parameter v 0)
    (Test.edge W input.up Slot.new (parameter v 1).up))
  have ia : i ⊆ a := fun _ k => ((h _).mp k).1
  have lower (x) (xi : x ∈ i) (y) (yx : y ∈ x) : y ∈ i := by
    obtain ⟨xa,t,tr,xt⟩ := (h _).mp xi
    have ya := oa.1 _ xa _ yx
    obtain ⟨s,ys,_⟩ := inj.1.2 _ ya
    have sl := (pair_mem_prod.mp (inj.1.1 ys)).2
    have st := (mono y ya x xa s sl t (sub tr) ys xt).mp yx
    exact (h _).mpr ⟨ya,s,ir.1.1 _ tr _ st,ys⟩
  have oi : OrdinalSet i :=
    ⟨lower,fun x hx => oa.2.1 x (ia hx),fun x hx y hy => oa.2.2 _ (ia hx) _ (ia hy)⟩
  have into (x) (xi : x ∈ i) (t) (xt : pair x t ∈ g) : t ∈ r := by
    obtain ⟨xa,s,sr,xs⟩ := (h _).mp xi
    exact (inj.1.2 x xa).unique xs xt ▸ sr
  obtain ⟨k,km,fn,read⟩ := restrict_graph W gm inj.1 im rm ia into
  have small := reduce_size W im am bm (identity_below W im ia) size
  have ilt : i ∈ r := by
    by_contra no
    have ri : r ⊆ i := by
      rcases comparable ir.1 oi with s|s
      · exact s
      by_cases e : i = r
      · exact e ▸ (show i ⊆ i from fun _ u => u)
      exact (no (ord_cut oi ir.1 s e)).elim
    exact ir.2 b br (restrict_below W rm im bm ri small)
  obtain ⟨j,jr,ij,e⟩ := cardinal_inside W rm ir.1 ilt
  have jm := W.down rm jr
  have jb : j ⊆ b := by
    rcases comparable ij.1 ib.1 with s|s
    · exact s
    by_cases eq : b = j
    · exact eq ▸ (show b ⊆ b from fun _ u => u)
    exact (ij.2 b (ord_cut ib.1 ij.1 s eq)
      (compose_injections W jm im bm (EqualSize.reverse W im jm e) small)).elim
  refine ⟨i,j,⟨ilt,jr,oi,ij,e,k,km,⟨fn,?_⟩,?_,?_⟩,ia,jb⟩
  · intro x y t xt yt
    exact inj.2 _ _ _ ((read x (pair_mem_prod.mp (fn.1 xt)).1 t).mp xt)
      ((read y (pair_mem_prod.mp (fn.1 yt)).1 t).mp yt)
  · intro t tr
    rw [full t (sub tr)]
    constructor
    · rintro ⟨x,xa,xt⟩
      have xi := (h _).mpr ⟨xa,t,tr,xt⟩
      exact ⟨x,xi,(read _ xi t).mpr xt⟩
    rintro ⟨x,xi,xt⟩
    exact ⟨x,ia xi,(read _ xi t).mp xt⟩
  intro x xi y yi s sr t tr xs yt
  exact mono _ (ia xi) _ (ia yi) _ (sub sr) _ (sub tr)
    ((read _ xi s).mp xs) ((read _ yi t).mp yt)

def CutData (M D L V a b p r : ZFSet.{u}) :=
  r = cut L V p ∧ r ∈ M ∧ Singular M r ∧ ¬ Fixed M r ∧
  (∃ d ∈ r, Cof M r d ∧ d ⊆ p ∧ p ⊆ D) ∧
  ∃ i j, IndexData M r i j ∧ i ⊆ a ∧ j ⊆ b ∧
    ∃ v ∈ r, pair (ord 0) v ∈ V ∧ D ∈ v ∧ b ∈ v

theorem all_cuts (h : Row M δ L V) (ix : IndexData M L a b) (w : Wide b L V)
    (p) (hp : p ∈ through (ord δ)) (pl : Limit p) :
    CutData M (ord δ) L V a b p (cut L V p) := by
  obtain ⟨i,rfl⟩ := through_iff.mp hp
  have lim := limit_code.mp pl
  have cm := h.cut_mem i.property
  obtain ⟨sing,d,dr,cf,dp⟩ := h.cut_singular i.property lim
  have nf := h.not_fixed (ix.bound h.space h.target w) i lim
  obtain ⟨v,vl,zero,bv⟩ := w
  obtain ⟨j,eq⟩ := coordinate (lim.pos.trans_le i.property)
  have vr : v ∈ initialUnion L V i.val := by
    rw [← eq] at zero
    rw [h.identify zero]
    exact h.site_below i.property lim (eq.trans_lt lim.pos)
  have br := sing.1.1.1.1 _ vr _ bv
  obtain ⟨x,y,bounds⟩ := smaller_index h.space h.target ix cm sing.1.1
    (fun _ k => (ZFSet.mem_sep.mp k).1) br
  have z := order_code.mpr (lim.pos.trans_le i.property)
  refine ⟨rfl,cm,sing,nf,⟨d,dr,cf,?_,sub_code i.property⟩,x,y,bounds.1,bounds.2.1,bounds.2.2,
    v,vr,zero,(h.scale.1.2.1 _ z _ vl zero).1,bv⟩
  rcases dp with rfl|lt
  · exact fun _ k => k
  exact (ordinal_code _).1 _ lt

end ClosedSites.Shared
end
