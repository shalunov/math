import IU13BNativePackedGameTree
import IU13BNativeFiniteInclusion

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.StemCode
open IU13B1.Large (sub_image)

namespace IU13B1.NativeProjection
variable {M E : ZFCModel.{0}} (e : Inclusion M E)

private theorem rowWindow_check {π i n x a : M.obj} :
    RowWindow E (e.j π) (e.j i) (e.j n) (e.j x) (e.j a) ↔ RowWindow M π i n x a := by
  have address {j k : M.obj} :
      Address E (e.j π) (e.j i) (e.j j) (e.j k) ↔ Address M π i j k := by
    rw [address_iff,address_iff,←e.ordered,e.graph]
  constructor
  · intro h j k jn kn ad
    exact (e.mem _ _).symm.trans ((h _ _ ((e.mem _ _).mpr jn) ((e.mem _ _).mpr kn)
      (address.mpr ad)).trans (e.mem _ _))
  · intro h j k jn kn ad
    obtain ⟨j,jn₀,rfl⟩ := (e.members _ _).mp jn
    obtain ⟨k,kn₀,rfl⟩ := (e.members _ _).mp kn
    exact (e.mem _ _).trans ((h _ _ jn₀ kn₀ (address.mp ad)).trans (e.mem _ _).symm)

private theorem inputWindow_check {π n l r z a : M.obj} :
    InputWindow E (e.j π) (e.j n) (e.j l) (e.j r) (e.j z) (e.j a) ↔
      InputWindow M π n l r z a := by
  have one : e.j M.one = E.one := (e.succ _).trans (congrArg E.succ e.zero)
  have two : e.j M.two = E.two := (e.succ _).trans (congrArg E.succ one)
  unfold InputWindow
  rw [←e.zero,←one,←two]
  exact and_congr (rowWindow_check e) (and_congr (rowWindow_check e) (rowWindow_check e))

theorem packedGameTree_check {π C U V T : M.obj}
    (j : CorrespondingProduct M U V C) (h : PackedGameTree M π C T) :
    PackedGameTree E (e.j π) (e.j C) (e.j T) := by
  intro b
  constructor
  · intro hb
    obtain ⟨v,vh,rfl⟩ := (e.members _ _).mp hb
    obtain ⟨n,l,r,z,u,p,g,rfl,hn,ls,rs,zs,win,cd⟩ := (h _).mp vh
    exact ⟨e.j n,e.j l,e.j r,e.j z,e.j u,e.j p,e.j g,
      (by simp only [PackNode,e.ordered]),e.natural ▸ (e.mem _ _).mpr hn,
      sub_image e ls,sub_image e rs,sub_image e zs,(inputWindow_check e).mpr win,
      (by simpa only [e.ordered] using (e.mem _ _).mpr cd)⟩
  · rintro ⟨n,l,r,z,u,p,g,rfl,hn,ls,rs,zs,win,cd⟩
    obtain ⟨v,vC,vEq⟩ := (e.members _ _).mp cd
    obtain ⟨n₀,p₀,g₀,u₀,rfl,_,_⟩ := (j _).mp vC
    simp only [e.ordered] at vEq
    obtain ⟨a,b⟩ := ordered_inj (M := E) vEq
    obtain ⟨hn₀,a'⟩ := ordered_inj (M := E) a
    obtain ⟨_,b'⟩ := ordered_inj (M := E) b
    obtain ⟨pp,gg⟩ := ordered_inj (M := E) a'
    obtain ⟨_,uu⟩ := ordered_inj (M := E) b'
    subst n
    subst p
    subst g
    subst u
    obtain ⟨l₀,ls₀,_,rfl⟩ := inclusion_finite_old e ls (finite_of_le (sub_bound ls) hn)
    obtain ⟨r₀,rs₀,_,rfl⟩ := inclusion_finite_old e rs (finite_of_le (sub_bound rs) hn)
    obtain ⟨z₀,zs₀,_,rfl⟩ := inclusion_finite_old e zs (finite_of_le (sub_bound zs) hn)
    have nw := (e.mem _ _).mp (e.natural.symm ▸ hn)
    have vT := (h _).mpr ⟨n₀,l₀,r₀,z₀,u₀,p₀,g₀,rfl,nw,ls₀,rs₀,zs₀,
      (inputWindow_check e).mp win,vC⟩
    simpa only [PackNode,e.ordered] using (e.mem _ _).mpr vT

end IU13B1.NativeProjection
