import IU13BNativeMSRankLift

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
variable {M : ZFCModel.{0}}

def OrdCompare (M : ZFCModel.{0}) (lt : Bool) (x y : M.obj) :=
  if lt then M.mem x y else x = y

theorem measuresBy_ordinal_compare {B B' U U' α p f h f' h' : M.obj}
    (mp : M.Map p B' B) (pU : MeasuresBy M B' B U' U p)
    (fil : PowerFilter M B U) (fil' : PowerFilter M B' U')
    (sc : ∀ D, M.mem D U → M.sub D B) (sc' : ∀ D, M.mem D U' → M.sub D B')
    (fm : M.Map f B α) (hm : M.Map h B α)
    (fm' : M.Map f' B' α) (hm' : M.Map h' B' α)
    (fr : ∀ a, M.mem a B' → M.app f' a = M.app f (M.app p a))
    (hr : ∀ a, M.mem a B' → M.app h' a = M.app h (M.app p a))
    (b : Bool) :
    LargePred M U' (fun a => OrdCompare M b (M.app f' a) (M.app h' a)) ↔
    LargePred M U (fun a => OrdCompare M b (M.app f a) (M.app h a)) := by
  have cut (C a z : M.obj) (am : M.Map a C α) (zm : M.Map z C α) :
      ∃ D, ∀ t, M.mem t D ↔ M.mem t C ∧ OrdCompare M b (M.app a t) (M.app z t) := by
    obtain ⟨D,d⟩ := M.cut C (push a (M.env z))
      (fun q => ∃ x y, M.atPair (q 1) (q 0) x ∧
        M.atPair (q 2) (q 0) y ∧ OrdCompare M b x y)
      (by cases b <;> unfold OrdCompare <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> sets16410)
    change ∀ t, M.mem t D ↔ M.mem t C ∧ ∃ x y, M.atPair a t x ∧
      M.atPair z t y ∧ OrdCompare M b x y at d
    refine ⟨D,fun t => (d t).trans (and_congr_right fun tc => ?_)⟩
    exact ⟨fun ⟨x,y,ax,ay,h⟩ => by rw [map_at am ax,map_at zm ay]; exact h,
      fun h => ⟨_,_,(am.2 _ tc).2,(zm.2 _ tc).2,h⟩⟩
  obtain ⟨D,d⟩ := cut _ _ _ fm hm
  obtain ⟨C,c⟩ := cut _ _ _ fm' hm'
  have L (B U D f h : M.obj) (fil : PowerFilter M B U) (sc : ∀ X, M.mem X U → M.sub X B)
      (hd : ∀ a, M.mem a D ↔ M.mem a B ∧ OrdCompare M b (M.app f a) (M.app h a)) :
      LargePred M U (fun a => OrdCompare M b (M.app f a) (M.app h a)) ↔ M.mem D U := by
    constructor
    · rintro ⟨X,hX,p⟩
      exact fil.2.2 _ _ hX (fun a ax => (hd _).mpr ⟨sc _ hX _ ax,p _ ax⟩)
        (fun a aa => ((hd a).mp aa).1)
    · intro hD
      exact ⟨D,hD,fun a aa => ((hd _).mp aa).2⟩
  have coh : ∀ a, M.mem a C ↔ M.mem a B' ∧ M.mem (M.app p a) D := by
    intro a
    rw [c]
    exact and_congr_right fun ab => by
      rw [fr _ ab,hr _ ab,d,and_iff_right (mp.2 _ ab).1]
  exact (L _ _ _ _ _ fil' sc' c).trans
    ((measuresBy_predicate mp pU (fun a h => ((d a).mp h).1) coh).trans (L _ _ _ _ _ fil sc d).symm)

end IU13B1.Large
