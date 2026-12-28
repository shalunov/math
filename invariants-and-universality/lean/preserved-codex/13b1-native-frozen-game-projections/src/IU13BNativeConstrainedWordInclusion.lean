import IU13BNativeRawConstrainedWords
import LoomPack

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU13B1.Large (sub_image)

namespace IU13B1.NativeProjection
variable {M E : ZFCModel.{0}} (e : Inclusion M E)
variable {F π i q T m n u v b₀ Q : M.obj}

private theorem memω_up {n : M.obj} (nw : M.mem n M.omega) :
    E.mem (e.j n) E.omega := e.natural ▸ (e.mem _ _).mpr nw

private theorem memω_down {n : M.obj} (nw : E.mem (e.j n) E.omega) :
    M.mem n M.omega := (e.mem _ _).mp (e.natural.symm ▸ nw)

private theorem sub_down {a b : M.obj} (s : E.sub (e.j a) (e.j b)) : M.sub a b :=
  fun j h => (e.mem j b).mp (s (e.j j) ((e.mem j a).mpr h))

private theorem address_check {j k : M.obj} :
    Address E (e.j π) (e.j i) (e.j j) (e.j k) ↔ Address M π i j k := by
  rw [address_iff,address_iff,←e.ordered,e.graph]

private theorem outside_check (g : Grid M π) {k : M.obj} :
    (¬∃ j, Address E (e.j π) (e.j i) j (e.j k)) ↔ ¬∃ j, Address M π i j k := by
  constructor
  · rintro h ⟨j,d⟩
    exact h ⟨_,(address_check e).mpr d⟩
  · rintro h ⟨j,d⟩
    obtain ⟨_,p,gm,_⟩ := grid_up g e
    obtain ⟨a,b,_,bw,z⟩ := (p _).mp (pair_domain gm (address_iff.mp d)).1
    have jw : E.mem j E.omega := (ordered_inj (M := E) z).2.symm ▸ bw
    obtain ⟨j₀,_,rfl⟩ := (e.members M.omega _).mp (e.natural.symm ▸ jw)
    exact h ⟨j₀,(address_check e).mp d⟩

private theorem observedGuard_check (grid : Grid M π) (bm : M.Map b₀ n M.omega)
    {k a b : M.obj} :
    ObservedGuard E (e.j π) (e.j i) (e.j m) (e.j n) (e.j u) (e.j v) (e.j b₀)
      (e.j k) (e.j a) (e.j b) ↔ ObservedGuard M π i m n u v b₀ k a b := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro j jk jm nr
      exact (e.mem _ _).symm.trans ((h.1 _ ((e.mem _ _).mpr jk) ((e.mem _ _).mpr jm)
        ((outside_check e grid).mpr nr)).trans (e.mem _ _))
    · intro l j jk ln ad
      exact (e.mem _ _).symm.trans ((h.2.1 _ _ ((e.mem _ _).mpr jk) ((e.mem _ _).mpr ln)
        ((address_check e).mpr ad)).trans (e.mem _ _))
    · intro j x jk jb
      exact (e.graph _ _ _).mp (h.2.2 _ _ ((e.mem _ _).mpr jk) ((e.graph _ _ _).mpr jb))
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro j jk jm nr
      obtain ⟨j,jk₀,rfl⟩ := (e.members _ _).mp jk
      exact (e.mem _ _).trans ((h.1 _ jk₀ ((e.mem _ _).mp jm)
        ((outside_check e grid).mp nr)).trans (e.mem _ _).symm)
    · intro l j jk ln ad
      obtain ⟨j,jk₀,rfl⟩ := (e.members _ _).mp jk
      obtain ⟨l,ln₀,rfl⟩ := (e.members _ _).mp ln
      exact (e.mem _ _).trans ((h.2.1 _ _ jk₀ ln₀ ((address_check e).mp ad)).trans (e.mem _ _).symm)
    · intro j x jk jb
      obtain ⟨j,jk₀,rfl⟩ := (e.members _ _).mp jk
      have bm' := map_image e bm
      obtain ⟨x,_,rfl⟩ := (e.members M.omega _).mp (pair_domain bm' jb).2
      exact (e.graph _ _ _).mpr (h.2.2 _ _ jk₀ ((e.graph _ _ _).mp jb))

theorem constrainedWord_check (grid : Grid M π) (pair : Pairing M q)
    (bm : M.Map b₀ n M.omega) {l s : M.obj} :
    ConstrainedWord E (e.j π) (e.j i) (e.j q) (e.j T) (e.j m) (e.j n) (e.j u) (e.j v) (e.j b₀)
      (e.j l) (e.j s) ↔ ConstrainedWord M π i q T m n u v b₀ l s := by
  constructor
  · intro h k t a b kw kl tm ts part
    have z := h (e.j k) (e.j t) (e.j a) (e.j b) (memω_up e kw) (sub_image e kl)
      (e.natural ▸ map_image e tm) (sub_image e ts) (partial_tape_image e pair tm part)
    exact ⟨(e.graph _ _ _).mp ((e.ordered _ _).symm ▸ z.1),
      (observedGuard_check e grid bm).mp z.2⟩
  · intro h k t a b kw kl tm ts part
    obtain ⟨k,kw₀,rfl⟩ := (e.members M.omega _).mp (e.natural.symm ▸ kw)
    obtain ⟨t,tm₀,rfl⟩ := inclusion_finite_map_old e kw₀ (e.natural.symm ▸ tm)
    obtain ⟨a₀,b₀',g⟩ := partial_tape_decode pair tm₀
    have fixed := partial_tape_image e pair tm₀ g
    obtain ⟨rfl,rfl⟩ := partial_tape_unique (pairing_image e pair) tm part fixed
    exact ⟨e.ordered _ _ ▸ (e.graph _ _ _).mpr
      (h _ _ _ _ kw₀ (sub_down e kl) tm₀ (sub_down e ts) g).1,
      (observedGuard_check e grid bm).mpr (h _ _ _ _ kw₀ (sub_down e kl) tm₀ (sub_down e ts) g).2⟩

theorem passingWords_check (grid : Grid M π) (pair : Pairing M q)
    (bm : M.Map b₀ n M.omega) (w : PassingWords M F π i q T m n u v b₀ Q) :
    PassingWords E (e.j F) (e.j π) (e.j i) (e.j q) (e.j T) (e.j m) (e.j n)
      (e.j u) (e.j v) (e.j b₀) (e.j Q) := by
  intro s
  constructor
  · intro hs
    obtain ⟨s,hs₀,rfl⟩ := (e.members _ _).mp hs
    obtain ⟨sf,l,lw,sm,ok⟩ := (w _).mp hs₀
    exact ⟨(e.mem _ _).mpr sf,e.j l,memω_up e lw,e.natural ▸ map_image e sm,
      (constrainedWord_check e grid pair bm).mpr ok⟩
  · rintro ⟨sf,l,lw,sm,ok⟩
    obtain ⟨s,sf₀,rfl⟩ := (e.members _ _).mp sf
    obtain ⟨l,lw₀,rfl⟩ := (e.members M.omega _).mp (e.natural.symm ▸ lw)
    exact (e.mem _ _).mpr ((w _).mpr ⟨sf₀,l,lw₀,inclusion_map_back e (e.natural.symm ▸ sm),
      (constrainedWord_check e grid pair bm).mp ok⟩)

end IU13B1.NativeProjection
