import IU13BNativeMSOrdinalPowerBank
import IU13BNativeMSLabelMeasure

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
namespace IU13B1.Large
variable {M : ZFCModel.{0}}

theorem native_power_label_image {X Y μ ν p A : M.obj}
    (pm : M.Map p X Y) (h : MeasuresBy M X Y μ ν p)
    (fil : PowerFilter M X μ) (sc : ∀ S, M.mem S μ → M.sub S X) (a : M.mem A μ) :
    ∃ B, M.mem B ν ∧ ∀ y, M.mem y B ↔
      M.mem y Y ∧ ∃ x, M.mem x A ∧ M.atPair p x y := by
  obtain ⟨B,b⟩ := M.cut Y (push A (M.env p))
    (fun s => ∃ x, M.mem x (s 1) ∧ M.atPair (s 2) x (s 0)) (by sets16410)
  change ∀ y, M.mem y B ↔ M.mem y Y ∧ ∃ x, M.mem x A ∧ M.atPair p x y at b
  obtain ⟨C,c⟩ := pull_rows X p B
  refine ⟨B,(h B C (fun y by' => ((b y).mp by').1) c).mp ?_,b⟩
  apply fil.2.2 _ _ a _ (fun x xc => ((c x).mp xc).1)
  intro x xa
  have xx := sc _ a _ xa
  obtain ⟨yY,xy⟩ := pm.2 _ xx
  exact (c x).mpr ⟨xx,_,xy,(b _).mpr ⟨yY,x,xa,xy⟩⟩

theorem native_power_label_filter {X Y μ ν p : M.obj}
    (pm : M.Map p X Y) (h : MeasuresBy M X Y μ ν p)
    (fil : PowerFilter M X μ) (sc' : ∀ S, M.mem S ν → M.sub S Y) :
    PowerFilter M Y ν := by
  refine ⟨?_,?_,?_⟩
  · exact (h Y X (fun _ h => h) (fun x => ⟨fun xx =>
      ⟨xx,_,(pm.2 _ xx).2,(pm.2 _ xx).1⟩,And.left⟩)).mp fil.1
  · intro S ss
    obtain ⟨C,c⟩ := pull_rows X p S
    obtain ⟨x,xc⟩ := fil.2.1 _ ((h S C (sc' _ ss) c).mpr ss)
    obtain ⟨_,y,_,ys⟩ := (c x).mp xc
    exact ⟨y,ys⟩
  · intro S D s sd dy
    obtain ⟨C,c⟩ := pull_rows X p S
    obtain ⟨B,b⟩ := pull_rows X p D
    have pos := (h S C (sc' _ s) c).mpr s
    refine (h D B dy b).mp (fil.2.2 _ _ pos ?_ (fun x bx => ((b x).mp bx).1))
    intro x xc
    obtain ⟨xx,y,xy,ys⟩ := (c x).mp xc
    exact (b x).mpr ⟨xx,y,xy,sd _ ys⟩

theorem native_power_label_decision {X Y μ ν p : M.obj}
    (pm : M.Map p X Y) (h : MeasuresBy M X Y μ ν p)
    (fil : PowerFilter M X μ) (dec : PowerDecision M X μ)
    (sc : ∀ S, M.mem S μ → M.sub S X) :
    PowerDecision M Y ν := by
  intro D dy
  obtain ⟨C,c⟩ := pull_rows X p D
  rcases dec C (fun x xc => ((c x).mp xc).1) with cp|⟨S,sp,away⟩
  · exact .inl ((h D C dy c).mp cp)
  · obtain ⟨R,rν,r⟩ := native_power_label_image pm h fil sc sp
    refine .inr ⟨R,rν,fun y yr yd => ?_⟩
    obtain ⟨_,x,xs,xy⟩ := (r y).mp yr
    exact away _ xs ((c x).mpr ⟨sc _ sp _ xs,y,xy,yd⟩)

theorem native_power_label_complete {k X Y μ ν p : M.obj}
    (pm : M.Map p X Y) (h : MeasuresBy M X Y μ ν p)
    (fil : PowerFilter M X μ) (co : CompleteOn M k μ)
    (sc : ∀ S, M.mem S μ → M.sub S X) (sc' : ∀ S, M.mem S ν → M.sub S Y) :
    CompleteOn M k ν := by
  intro d g dk gm
  obtain ⟨R,r⟩ := M.relate d μ (push X (push p (M.env g)))
    (fun s => ∀ x, M.mem x (s 1) ↔ M.mem x (s 2) ∧
      ∃ y D, M.atPair (s 3) x y ∧ M.atPair (s 4) (s 0) D ∧ M.mem y D) (by sets16410)
  change M.Rel d μ R (fun i C => ∀ x, M.mem x C ↔ M.mem x X ∧
    ∃ y D, M.atPair p x y ∧ M.atPair g i D ∧ M.mem y D) at r
  obtain ⟨F,fm,f⟩ := select r (by
    intro i id
    obtain ⟨C,c⟩ := pull_rows X p (M.app g i)
    have gi := (gm.2 _ id).1
    refine ⟨C,(h _ _ (sc' _ gi) c).mpr gi,fun x => (c x).trans ?_⟩
    refine and_congr_right fun _ => ?_
    exact ⟨fun ⟨y,xy,ya⟩ => ⟨y,_,xy,(gm.2 _ id).2,ya⟩,
      fun ⟨y,D,xy,iD,yd⟩ => ⟨y,xy,(map_at gm iD) ▸ yd⟩⟩)
  obtain ⟨A,am,meet⟩ := co _ _ dk fm
  obtain ⟨B,bn,b⟩ := native_power_label_image pm h fil sc am
  refine ⟨B,bn,fun i id y yB => ?_⟩
  obtain ⟨_,x,xa,xy⟩ := (b _).mp yB
  obtain ⟨_,y',D,xy',iD,yd⟩ := (f _ id x).mp (meet _ id _ xa)
  have e := (map_at pm xy').symm.trans (map_at pm xy)
  exact e ▸ ((map_at gm iD) ▸ yd)

end IU13B1.Large
