import TightRows1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (B : Ground M l) {a b c t i j x y z w q d e r p f g u J F X A D S O H K Y : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

variable {T U : GPanel C}

structure Coherent (T U : GPanel C) : Prop where
  same : ∀ x ∈ T.d, ∀ y ∈ T.d, x ∈ U.d → y ∈ U.d → (pair x y ∈ T.e ↔ pair x y ∈ U.e)
  clearL : ∀ i x z, Paint T.r i x z → ¬ BlockedAt U.r i z
  clearR : ∀ i x z, Paint U.r i x z → ¬ BlockedAt T.r i z

theorem Coherent.symm (m : Coherent T U) : Coherent U T :=
  ⟨fun _ a _ b c d => (m.same _ c _ d a b).symm,m.clearR,m.clearL⟩

def Painted (T U : GPanel C) (i x z : ZFSet.{u}) := Paint T.r i x z ∨ Paint U.r i x z

def GPool (T U : GPanel C) :=
  (T.r ∪ U.r) ∪ Blanks M b (T.D ∪ U.D) (T.d ∪ U.d) (T.r ∪ U.r)

theorem pool_paint : Paint (GPool T U) i x z ↔ Painted T U i x z :=
  mark_paint.trans mem_union

include B v in
theorem pool_mark (T U : GPanel C) : Marked (T.D ∪ U.D) (T.d ∪ U.d) (GPool T U) :=
  mark_all B v (fun _ m => (mem_union.mp m).elim (fun h => T.view.graph.1 h)
    (fun h => U.view.graph.1 h))

include B v in
theorem pool_support (T U : GPanel C) : Support M c b a (GPool T U) := by
  have w := T.view.entries.merge B v U.view.entries
  exact w.merge B v (blanks_small B v ((T.stages B v).sum B (U.stages B v) B.omega_square)
    ((T.size B v).sum B (U.size B v) B.omega_square)
    (fun _ m => (mem_union.mp m).elim (fun i => T.form.second.1 i)
      (fun i => U.form.second.1 i)) w.1)

include B v s in
theorem pool_clear (h : Coherent T U) (m : Painted T U i x z) :
    ¬ BlockedAt (GPool T U) i z := by
  intro l
  rcases mem_union.mp l with l|l
  · rcases mem_union.mp l with l|l <;> rcases m with m|m
    · exact T.clear B v s m l
    · exact h.clearR _ _ _ m l
    · exact h.clearL _ _ _ m l
    exact U.clear B v s m l
  obtain ⟨_,_,_,_,t,n⟩ := rel_mem.mp l
  obtain rfl := (pair_inj.mp t).2
  obtain ⟨_,a,k⟩ := Paint.typed (T.view.entries.merge B v U.view.entries) (mem_union.mpr m)
  exact n ⟨_,a,(has_image_iff B v.second.1 a k).mpr (mem_union.mpr m)⟩

include B s in
theorem Painted.where_at (m : Painted T U i x z) :
    i ∈ T.D ∪ U.D ∧ z ∈ T.d ∪ U.d := by
  rcases m with m|m
  · have t := T.image B s m
    exact ⟨mem_union.mpr (.inl t.1),mem_union.mpr (.inl t.2.1)⟩
  have t := U.image B s m
  exact ⟨mem_union.mpr (.inr t.1),mem_union.mpr (.inr t.2.1)⟩

include B s in
theorem Painted.permit (h : Overlap T U p) (m : Painted T U i x z) :
    ImagePermit C F J i x z p := by
  have f : ∀ W : GPanel C, pair p W.base ∈ P.locked.orderCode → Paint W.r i x z →
      ImagePermit C F J i x z p := by
    intro W l a
    obtain ⟨y,n,u⟩ := ((W.view.admits B s a).paint).2.2
    exact ⟨y,n.lower (P := P) l,u.lower l⟩
  exact m.elim (f T h.left) (f U h.right)

include B v s in
theorem pool_column (h : Coherent T U) (l : Overlap T U p) (kb : K ∈ b) :
    Column C J F (Crop M {K} (GPool T U)) p K := by
  have m := pool_support B v T U
  have km := singleton_in B.space (B.transitive v.second.1 kb)
  have y {i x} (k : Paint (Crop M {K} (GPool T U)) i x K) : Painted T U i x K :=
    pool_paint.mp ((Paint.crop B m v.second.1).mp k).1
  refine ⟨m.shrink B v.first.1 (crop_in B km m.1) (crop_sub _ _ _),?_,
    fun _ _ k n => pool_clear B v s h (y k) (crop_sub _ _ _ n),
    fun _ _ k => (y k).permit B s l⟩
  intro i A t
  obtain ⟨_,z,k,r⟩ := (crop_at B m.1).mp t
  rwa [mem_singleton.mp k] at r
end IU1634.Internal
