import IU13BNativeFiniteInclusion
import IU13BNativeOrdinalTree

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge.Rank.Height
open IU13B.ModelBT.Wadge.Projective (map_image app_image)
open IU13B1.Large (sub_image)

namespace IU13B1.NativeProjection
variable {M E : ZFCModel.{0}} (e : Inclusion M E)

private theorem sub_back {a b : M.obj} (s : E.sub (e.j a) (e.j b)) :
    M.sub a b := fun i hi => (e.mem i b).mp (s (e.j i) ((e.mem i a).mpr hi))

private theorem omega_up {n : M.obj} (h : M.mem n M.omega) :
    E.mem (e.j n) E.omega := e.natural ▸ (e.mem _ _).mpr h

private theorem omega_back {n : M.obj} (h : E.mem (e.j n) E.omega) :
    M.mem n M.omega := (e.mem _ _).mp (e.natural.symm ▸ h)

private theorem child_check {s t : M.obj} :
    child E E.omega (e.j s) (e.j t) ↔ child M M.omega s t := by
  constructor
  · rintro ⟨n,m,hn,rfl,as₀,at₀,sub⟩
    obtain ⟨k,kw,rfl⟩ := (e.members M.omega _).mp (e.natural.symm ▸ hn)
    have sm : E.Map (e.j s) (e.j k) (e.j M.omega) := e.natural.symm ▸ as₀
    have tm : E.Map (e.j t) (e.j (M.succ k)) (e.j M.omega) := by
      rw [e.succ,e.natural]
      exact at₀
    exact ⟨k,_,kw,rfl,inclusion_map_back e sm,inclusion_map_back e tm,sub_back e sub⟩
  · rintro ⟨n,m,hn,rfl,sm,tm,sub⟩
    refine ⟨e.j n,E.succ (e.j n),omega_up e hn,rfl,e.natural ▸ map_image e sm,?_,sub_image e sub⟩
    rw [←e.succ,←e.natural]
    exact map_image e tm

theorem rankedNode_check {F d κ n p g : M.obj} :
    RankedNode E (e.j F) (e.j d) (e.j κ) (e.j n) (e.j p) (e.j g) ↔
      RankedNode M F d κ n p g := by
  constructor
  · rintro ⟨hn,sub,v,gm,r⟩
    have mm := inclusion_map_back e gm
    refine ⟨omega_back e hn,sub_back e sub,?_,mm,?_⟩
    · intro s t i j hs ht st di dj hi hj jp
      apply (e.mem _ _).mp
      exact v _ _ _ _ ((e.mem _ _).mpr hs) ((e.mem _ _).mpr ht) (sub_image e st)
        ((e.graph _ _ _).mpr di) ((e.graph _ _ _).mpr dj)
        ((e.mem _ _).mpr hi) ((e.mem _ _).mpr hj) ((e.mem _ _).mpr jp)
    · intro s t i j hs ht di dj hi hj ip jp st
      have up := r _ _ _ _ ((e.mem _ _).mpr hs) ((e.mem _ _).mpr ht)
        ((e.graph _ _ _).mpr di) ((e.graph _ _ _).mpr dj) ((e.mem _ _).mpr hi)
        ((e.mem _ _).mpr hj) ((e.mem _ _).mpr ip) ((e.mem _ _).mpr jp) ((child_check e).mpr st)
      rw [app_image e mm hi,app_image e mm hj] at up
      exact (e.mem _ _).mp up
  · rintro ⟨hn,sub,v,gm,r⟩
    refine ⟨omega_up e hn,sub_image e sub,?_,map_image e gm,?_⟩
    · intro s t i j hs ht st di dj hi hj jp
      obtain ⟨a,ha,rfl⟩ := (e.members _ _).mp hs
      obtain ⟨b,hb,rfl⟩ := (e.members _ _).mp ht
      obtain ⟨c,hc,rfl⟩ := (e.members _ _).mp hi
      obtain ⟨d₀,hd,rfl⟩ := (e.members _ _).mp hj
      exact (e.mem _ _).mpr (v _ _ _ _ ha hb (sub_back e st) ((e.graph _ _ _).mp di)
        ((e.graph _ _ _).mp dj) hc hd ((e.mem _ _).mp jp))
    · intro s t i j hs ht di dj hi hj ip jp st
      obtain ⟨a,ha,rfl⟩ := (e.members _ _).mp hs
      obtain ⟨b,hb,rfl⟩ := (e.members _ _).mp ht
      obtain ⟨c,hc,rfl⟩ := (e.members _ _).mp hi
      obtain ⟨d₀,hd,rfl⟩ := (e.members _ _).mp hj
      rw [app_image e gm hc,app_image e gm hd]
      exact (e.mem _ _).mpr (r _ _ _ _ ha hb ((e.graph _ _ _).mp di)
        ((e.graph _ _ _).mp dj) hc hd ((e.mem _ _).mp ip) ((e.mem _ _).mp jp)
        ((child_check e).mp st))

theorem rankedTree_check {F d κ T : M.obj} (h : RankedTree M F d κ T) :
    RankedTree E (e.j F) (e.j d) (e.j κ) (e.j T) := by
  intro z
  constructor
  · intro m
    obtain ⟨v,vm,rfl⟩ := (e.members _ _).mp m
    obtain ⟨n,p,g,rfl,npg⟩ := (h _).mp vm
    exact ⟨e.j n,e.j p,e.j g,(e.ordered _ _).trans
      (congrArg (E.ordered (e.j n)) (e.ordered _ _)),(rankedNode_check e).mpr npg⟩
  · rintro ⟨n,p,g,rfl,hn,su,v,gm,win⟩
    obtain ⟨i,iw,rfl⟩ := (e.members M.omega _).mp (e.natural.symm ▸ hn)
    have fin : FiniteSet E p := finite_of_le (sub_bound su) hn
    obtain ⟨q,_,_,rfl⟩ := inclusion_finite_old e su fin
    obtain ⟨f,_,rfl⟩ := inclusion_finite_map_old e iw gm
    have old : RankedNode M F d κ i q f :=
      (rankedNode_check e).mp ⟨hn,su,v,gm,win⟩
    have m := (e.mem (M.ordered i (M.ordered q f)) T).mpr
      ((h _).mpr ⟨i,q,f,rfl,old⟩)
    rw [e.ordered,e.ordered] at m
    exact m

end IU13B1.NativeProjection
