import GroundRule1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

/- Internal wellorder codes, constructed from GCH at the ordinals
needed for the support enumerators and the choice of stronger conditions. -/

def Ranked (M X : ZFSet.{u}) := X ∈ M ∧ ∃ k ∈ M, Infinite M k ∧ Below M X k

variable {X Y Z K T : ZFSet.{u}} (B : Ground M l)

include B
theorem Ranked.subset (h : Ranked M Y) (hx : X ∈ M) (s : X ⊆ Y) : Ranked M X := by
  obtain ⟨hy,k,hk,w,u⟩ := h
  exact ⟨hx,k,hk,w,B.compose hx hk (B.below_sub hx hy s) u⟩

theorem Ground.image_power (_hx : X ∈ M) (hy : Y ∈ M) (a : Below M X Y)
    {A C} (p : Pow M X A) (q : Pow M Y C) : Below M A C := by
  obtain ⟨F,hf,k⟩ := a
  let code := fun x y : ZFSet.{u} => ∀ t ∈ M, t ∈ y ↔ ∃ r ∈ M, r ∈ x ∧ pair r t ∈ F
  let R := relation A C code
  have hr : R ∈ M := B.rel p.1 q.1 (by unfold code; internal_def)
  refine ⟨R,hr,⟨fun _ h => (mem_sep.mp h).1,?_⟩,?_⟩
  · intro x u
    have m := B.transitive p.1 u
    let s := fun t => ∃ r ∈ M, r ∈ x ∧ pair r t ∈ F
    let y := ZFSet.sep s Y
    have ym : y ∈ M := B.sep hy (by unfold s; internal_def)
    have yc : y ∈ C := (q.2 _).mpr ⟨ym,fun _ h => (mem_sep.mp h).1⟩
    have l (t) : t ∈ y ↔ s t := mem_sep.trans (and_iff_right_of_imp (by
      rintro ⟨_,_,_,h⟩
      exact (pair_mem_prod.mp (k.1.1 h)).2))
    refine ⟨y,rel_mem.mpr ⟨u,yc,fun t _ => l t⟩,?_⟩
    intro z hz
    obtain ⟨_,cz,c⟩ := rel_mem.mp hz
    exact ZFSet.ext fun t => ⟨fun h => (l t).mpr ((c t
      (B.transitive (B.transitive q.1 cz) h)).mp h),
      fun h => (c t (B.transitive ym h)).mpr ((l t).mp h)⟩
  have back {x x' y} (u : pair x y ∈ R) (v : pair x' y ∈ R) : x ⊆ x' := by
    obtain ⟨cx,_,e⟩ := rel_mem.mp u
    intro r h
    obtain ⟨t,ht,_⟩ := k.1.2 _ (((p.2 _).mp cx).2 h)
    have tm := B.transitive hy (pair_mem_prod.mp (k.1.1 ht)).2
    obtain ⟨r',_,h',k'⟩ := ((rel_mem.mp v).2.2 _ tm).mp
      ((e _ tm).mpr ⟨r,B.transitive (B.transitive p.1 cx) h,h,ht⟩)
    exact (k.2 _ _ _ k' ht) ▸ h'
  exact fun _ _ _ u v => ZFSet.ext fun _ => ⟨fun t => back u v t,fun t => back v u t⟩

theorem Ranked.power (h : Ranked M X) (p : Pow M X Y) : Ranked M Y := by
  obtain ⟨hx,k,hk,w,u⟩ := h
  obtain ⟨d,hd,n,C,hc,sub,f,hf,i,_⟩ := B.gch _ hk w
  have v : Pow M k C := ⟨hc,fun z => ⟨fun e =>
    ⟨B.transitive hc e,(sub z (B.transitive hc e)).mp e⟩,fun e => (sub z e.1).mpr e.2⟩⟩
  exact ⟨p.1,d,hd,infinite_up w n,B.compose p.1 hd (B.image_power hx hk u p v) ⟨f,hf,i⟩⟩

theorem Ranked.product (h : Ranked M T) (hx : X ∈ M) (hy : Y ∈ M)
    (sx : X ⊆ T) (sy : Y ⊆ T) : Ranked M (prod X Y) := by
  obtain ⟨A,p⟩ := B.space.power h.1
  obtain ⟨C,q⟩ := B.space.power p.1
  apply Ranked.subset B (Ranked.power B (Ranked.power B h p) q) (B.space.prod hx hy)
  intro z hz
  obtain ⟨x,a,y,b,rfl⟩ := mem_prod.mp hz
  have i := B.transitive hx a
  have j := B.transitive hy b
  refine (q.2 _).mpr ⟨B.space.pairing i j,?_⟩
  intro t ht
  rcases mem_pair.mp ht with rfl|rfl
  · exact (p.2 _).mpr ⟨singleton_in B.space i,fun _ k => (mem_singleton.mp k).symm ▸ sx a⟩
  exact (p.2 _).mpr ⟨B.space.double i j,fun _ k => (mem_pair.mp k).elim
    (fun e => e.symm ▸ sx a) (fun e => e.symm ▸ sy b)⟩

theorem Ground.rank_subsets (h : Ranked M X) (hy : Y ∈ M) (s : ∀ y ∈ Y, y ⊆ X) : Ranked M Y := by
  obtain ⟨A,p⟩ := B.space.power h.1
  exact Ranked.subset B (Ranked.power B h p) hy (fun y a => (p.2 y).mpr ⟨B.transitive hy a,s y a⟩)

end IU1634.Internal
