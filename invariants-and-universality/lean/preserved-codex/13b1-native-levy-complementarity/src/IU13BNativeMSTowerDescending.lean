import IU13BNativeMSFactorLift

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def StageFunctions (M : ZFCModel.{0}) (α Y H : M.obj) :=
  ∀ i, M.mem i M.omega → M.Map (M.app H i) (M.app Y i) α

def StageProjection (M : ZFCModel.{0}) (Y P : M.obj) :=
  ∀ i, M.mem i M.omega → M.Map (M.app P i) (M.app Y (M.succ i)) (M.app Y i)

def StageCoherence (M : ZFCModel.{0}) (A Y P : M.obj) :=
  ∀ i, M.mem i M.omega → M.mem (M.app A i) (M.app Y i) ∧
    M.app (M.app P i) (M.app A (M.succ i)) = M.app A i

theorem no_descending_ordinal_map {α F : M.obj} (fm : M.Map F M.omega α)
    (desc : ∀ i, M.mem i M.omega → M.mem (M.app F (M.succ i)) (M.app F i)) : False := by
  obtain ⟨B,b⟩ := M.cut α (M.env F)
    (fun s => ∃ i, M.atPair (s 1) i (s 0)) (by sets16410)
  change ∀ z, M.mem z B ↔ M.mem z α ∧ ∃ i, M.atPair F i z at b
  have v := fm.2 _ M.laws.infinity.1.1
  obtain ⟨z,zB,min⟩ := M.laws.foundation _ (nonempty_set ((b _).mpr ⟨v.1,_,v.2⟩))
  obtain ⟨_,i,fx⟩ := (b _).mp zB
  have iw := (pair_domain fm fx).1
  have next := fm.2 _ (M.laws.infinity.1.2 _ iw)
  exact min _ ((map_at fm fx) ▸ desc _ iw) ((b _).mpr ⟨next.1,_,next.2⟩)

theorem descending_stage_functions_no_coherent_labels {α T Z Y P H B : M.obj}
    (hm : M.Map H M.omega T) (bm : M.Map B M.omega Z)
    (hf : StageFunctions M α Y H)
    (coherent : StageCoherence M B Y P)
    (strict : ∀ i, M.mem i M.omega →
      M.mem (M.app (M.app H (M.succ i)) (M.app B (M.succ i)))
        (M.app (M.app H i) (M.app (M.app P i) (M.app B (M.succ i))))) : False := by
  obtain ⟨F,r⟩ := M.relate M.omega α (push H (M.env B))
    (fun s => ∃ f b, M.atPair (s 2) (s 0) f ∧ M.atPair (s 3) (s 0) b ∧ M.atPair f b (s 1))
    (by sets16410)
  change M.Rel M.omega α F (fun i v => ∃ f b,
    M.atPair H i f ∧ M.atPair B i b ∧ M.atPair f b v) at r
  obtain ⟨fm,code⟩ := r.map (by
    intro i iw
    have h := hf _ iw
    have v := h.2 _ (coherent _ iw).1
    refine ⟨_,v.1,⟨_,_,(hm.2 _ iw).2,(bm.2 _ iw).2,v.2⟩,?_⟩
    rintro x _ ⟨f,b,h',b',fb⟩
    rw [←map_at hm h',←map_at bm b'] at fb
    exact (map_at h fb).symm)
  have value i (iw : M.mem i M.omega) :
      M.app F i = M.app (M.app H i) (M.app B i) := by
    obtain ⟨f,b,h',b',fb⟩ := code _ iw
    rw [←map_at hm h',←map_at bm b'] at fb
    exact (map_at (hf _ iw) fb).symm
  exact no_descending_ordinal_map fm (fun i iw => by
    rw [value _ iw,value _ (M.laws.infinity.1.2 _ iw),←(coherent _ iw).2]
    exact strict _ iw)

end IU13B1.Large
