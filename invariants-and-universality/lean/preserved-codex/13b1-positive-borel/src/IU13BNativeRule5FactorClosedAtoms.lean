import IU13BNativeRule5FactorWide

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000

open IU16410 IU16410.ZFCModel IU13B1.Large
open IU13B1.Large.Emb

namespace IU13B1.RankClock.Rule5.Factor

variable {V : ZFCModel.{0}}

private def Literal (V : ZFCModel.{0}) (b : Prop) (x y : V.obj) :=
  (b ∧ x = y) ∨ (¬b ∧ V.mem x y)

private def atomIn (V : ZFCModel.{0}) (X C D i l : V.obj) (b : Prop) :=
  ∀ s, V.mem s X → (V.mem s D ↔ V.mem s C ∧
    ∃ x, V.mem x X ∧ ∃ y, V.mem y X ∧ DeriveEdge V X s i x ∧ DeriveEdge V X s l y ∧ Literal V b x y)

private theorem atomIn_adm (V : ZFCModel.{0}) (b : Prop) :
    Adm V (fun X s => atomIn V X (s 0) (s 1) (s 2) (s 3) b) := by
  classical
  have a := derive_edge_adm_wide V 7 4 2 5 (by decide) (by decide) (by decide)
  have r := derive_edge_adm_wide V 7 4 3 6 (by decide) (by decide) (by decide)
  have k : Adm V (fun _ s => Literal V b (s 5) (s 6)) := by
    by_cases e : b
    · exact (Emb.equal V 5 6).congr fun _ _ => by simp [Literal,e]
    · exact (Emb.member V 5 6).congr fun _ _ => by simp [Literal,e]
  refine ((Emb.member V 4 1).iff ((Emb.member V 4 0).and
    (((a.and (r.and k)).some 6).some 5)) |>.all 4).congr ?_
  intro X s
  simp (disch := decide) only [atomIn,Function.update_self,Function.update_of_ne]

theorem image_slice_atom
    {X Y j A U n C TU D E i l : V.obj} (e : Elementary V X Y j)
    (tx : V.isTrans X) (ty : V.isTrans Y)
    (aX : V.mem A X) (cX : V.mem C X) (dX : V.mem D X)
    (iX : V.mem i X) (lX : V.mem l X) (fi : V.app j i = i) (fl : V.app j l = l)
    (ni : V.mem i n) (nl : V.mem l n)
    (src : codes V n A C) (trg : codes V n U TU)
    (into : V.sub TU (V.app j C)) (uY : V.sub U Y)
    (b : Prop) (old : atom V C D i l b) (new : atom V TU E i l b) :
    ImageSlice V j TU D E := by
  have read : atomIn V X C D i l b := by
    intro s sX
    rw [old]
    refine and_congr_right fun cs => ?_
    have m := (src _).mp cs
    have ix := tx _ aX _ (m.2 _ ni).1
    have lx := tx _ aX _ (m.2 _ nl).1
    exact ⟨fun f => ⟨_,ix,_,lx,(derive_edge_iff tx sX iX ix).mpr (m.2 _ ni).2,
      (derive_edge_iff tx sX lX lx).mpr (m.2 _ nl).2,f⟩,by
        rintro ⟨x,xx,y,yx,rx,ry,t⟩
        have a := map_at m ((derive_edge_iff tx sX iX xx).mp rx)
        have z := map_at m ((derive_edge_iff tx sX lX yx).mp ry)
        exact a.symm ▸ (z.symm ▸ t)⟩
  have vals : ∀ k, k < 4 → V.mem ((push C (push D (push i (V.env l)))) k) X := by
    intro k hk
    have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact cX
    · exact dX
    · exact iX
    · exact lX
  have transfer := elementary_transfer_parameters e (atomIn_adm V b) 4
    (push C (push D (push i (V.env l)))) lX vals
  have image : atomIn V Y (V.app j C) (V.app j D) i l b := by
    rw [← fi,← fl]
    exact transfer.mp read
  have iY : V.mem i Y := fi ▸ (e.1.2 _ iX).1
  have lY : V.mem l Y := fl ▸ (e.1.2 _ lX).1
  intro s
  rw [new]
  refine and_congr_right fun hs => ?_
  have sY := ty _ (e.1.2 _ cX).1 _ (into _ hs)
  have sm := (trg _).mp hs
  have ix := uY _ (sm.2 _ ni).1
  have lx := uY _ (sm.2 _ nl).1
  have img := image _ sY
  constructor
  · intro q
    exact img.mpr ⟨into _ hs,_,ix,_,lx,(derive_edge_iff ty sY iY ix).mpr (sm.2 _ ni).2,
      (derive_edge_iff ty sY lY lx).mpr (sm.2 _ nl).2,q⟩
  · intro q
    obtain ⟨_,x,xx,y,yx,rx,ry,v⟩ := img.mp q
    have a := map_at sm ((derive_edge_iff ty sY iY xx).mp rx)
    have z := map_at sm ((derive_edge_iff ty sY lY yx).mp ry)
    exact a.symm ▸ (z.symm ▸ v)

end IU13B1.RankClock.Rule5.Factor
