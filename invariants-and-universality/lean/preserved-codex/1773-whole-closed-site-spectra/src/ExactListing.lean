import SiteSpectrum
import IU1772ResolveRecursion

/-! Enumerate an arbitrary bounded ground set of ordinals with the
owner's bounded rank relation, retaining its exact domain and range. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
universe u
namespace ClosedSites.Shared
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Model
open scoped Classical
variable {M D L V S T E J a b i j k r x y z f g X Y : ZFSet.{u}} {δ : Ordinal.{u}}
open MixedBV.Ground.Relative.Native MixedBV.Ground.Relative.Native.Signed
open MixedBV.Ground.Relative.Native.Signed.Fusion

structure Listing (a L X f : ZFSet.{u}) : Prop where
  inject : Injects a L f
  range : ∀ y, y ∈ X ↔ ∃ i ∈ a, pair i y ∈ f
  strict : ∀ i ∈ a, ∀ j ∈ a, ∀ x ∈ L, ∀ y ∈ L,
    pair i x ∈ f → pair j y ∈ f → (i ∈ j ↔ x ∈ y)

theorem listing (W : Space M) (hl : L ∈ M) (o : OrdinalSet L)
    (hx : X ∈ M) (sub : X ⊆ L) :
    ∃ a ∈ M, a ⊆ L ∧ OrdinalSet a ∧ ∃ f ∈ M, Listing a L X f := by
  obtain ⟨Y,hy⟩ := W.power (W.prod hl hx)
  let F := ranks L X Y
  have fm : F ∈ M := ranks_mem W hl hx hy.1
  have fs : F ⊆ prod L X := rel_sub
  have good : CorrectBefore X F L := ranks_correct o ((hy.2 _).mpr ⟨fm,fs⟩)
  have fill (i) (hi : i ∈ L) (x) (xx : x ∈ X) (upper : AboveEarlier X F i x) :
      ∃ y, pair i y ∈ F ∧ (y ∈ x ∨ y = x) := by
    obtain ⟨y,⟨yl,⟨yx,above⟩,least⟩,_⟩ :=
      o.least (d := fun y => y ∈ X ∧ AboveEarlier X F i y) ⟨x,sub xx,xx,upper⟩
    refine ⟨y,(good _ hi _ yx).mpr ⟨above,fun w wy wx e => least _ wy ⟨wx,e⟩⟩,?_⟩
    exact (or_assoc.mpr (o.2.2 y yl x (sub xx))).resolve_right (fun h => least _ h ⟨xx,upper⟩)
  have prior (i x) (ix : pair i x ∈ F) (j) (ji : j ∈ i) : ∃ y ∈ x, pair j y ∈ F := by
    obtain ⟨il,xx⟩ := pair_mem_prod.mp (fs ix)
    have ab := ((good _ il _ xx).mp ix).1
    obtain ⟨y,e,_⟩ := fill j (o.1 _ il _ ji) x xx
      (fun k kj => ab k (o.2.1 _ il _ ji _ kj))
    exact ⟨y,ab _ ji _ (pair_mem_prod.mp (fs e)).2 e,e⟩
  have bound (i) : ∀ x, pair i x ∈ F → i ⊆ x := by
    induction i using ZFSet.inductionOn with
    | _ i ih =>
      intro x ix j ji
      obtain ⟨y,yx,jy⟩ := prior i x ix j ji
      have jl := (pair_mem_prod.mp (fs jy)).1
      have yl := sub (pair_mem_prod.mp (fs jy)).2
      rcases eq_or_ne j y with rfl|ne
      · exact yx
      exact o.2.1 _ (sub (pair_mem_prod.mp (fs ix)).2) _ yx _
        (ord_cut (o.sub jl) (o.sub yl) (ih _ ji _ jy) ne)
  have onto (x) (xx : x ∈ X) : ∃ i, pair i x ∈ F := by
    by_contra! miss
    have earlier (i) (il : i ∈ L) : ∃ y ∈ x, pair i y ∈ F := by
      induction i using ZFSet.inductionOn with
      | _ i ih =>
        have ab : AboveEarlier X F i x := by
          intro j ji y _ jy
          obtain ⟨z,zx,jz⟩ := ih j ji (o.1 _ il _ ji)
          exact (ranks_unique o sub good fs jz jy) ▸ zx
        obtain ⟨y,e,k⟩ := fill _ il _ xx ab
        exact ⟨y,k.resolve_right (fun eq => miss _ (eq ▸ e)),e⟩
    obtain ⟨y,yx,xy⟩ := earlier x (sub xx)
    exact mem_irrefl _ (bound x y xy yx)
  have v := two hx fm
  obtain ⟨a,am,dom⟩ := select W hl v (Test.someIn W (parameter v 0)
    (Test.edge W input.up Slot.new (parameter v 1).up))
  have incl : a ⊆ L := fun z hz => ((dom z).mp hz).1
  have inside {i x} (h : pair i x ∈ F) : i ∈ a :=
    (dom _).mpr ⟨(pair_mem_prod.mp (fs h)).1,x,(pair_mem_prod.mp (fs h)).2,h⟩
  have oa : OrdinalSet a := by
    refine ⟨?_,fun i h => o.2.1 _ (incl h),fun i h j k => o.2.2 _ (incl h) _ (incl k)⟩
    intro i hi j ji
    obtain ⟨_,x,_,ix⟩ := (dom _).mp hi
    obtain ⟨y,_,jy⟩ := prior _ _ ix _ ji
    exact inside jy
  refine ⟨a,am,incl,oa,F,fm,⟨⟨⟨?_,?_⟩,fun _ _ _ h k => ranks_injective o good fs h k⟩,?_,?_⟩⟩
  · intro z hz
    obtain ⟨i,_,x,xx,rfl⟩ := mem_prod.mp (fs hz)
    exact pair_mem_prod.mpr ⟨inside hz,sub xx⟩
  · intro i hi
    obtain ⟨_,x,_,ix⟩ := (dom _).mp hi
    exact ⟨x,ix,fun y iy => ranks_unique o sub good fs iy ix⟩
  · intro y
    exact ⟨fun hy => by obtain ⟨i,h⟩ := onto _ hy; exact ⟨i,inside h,h⟩,
      fun ⟨_,_,h⟩ => (pair_mem_prod.mp (fs h)).2⟩
  · intro i ia j ja x _ y _ ix jy
    have xx := (pair_mem_prod.mp (fs ix)).2
    have yx := (pair_mem_prod.mp (fs jy)).2
    refine ⟨fun ij => ((good _ (incl ja) _ yx).mp jy).1 _ ij _ xx ix,fun xy => ?_⟩
    rcases oa.2.2 i ia j ja with lt|eq|gt
    · exact lt
    · subst j
      exact (mem_irrefl _ (ranks_unique o sub good fs ix jy ▸ xy)).elim
    exact (mem_asymm xy (((good _ (incl ia) _ xx).mp ix).1 _ gt _ yx jy)).elim

end ClosedSites.Shared
end
