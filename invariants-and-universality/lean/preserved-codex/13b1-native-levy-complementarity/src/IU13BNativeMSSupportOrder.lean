import IU13BNativeMSSupportRankObject

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
variable {M : ZFCModel.{0}}

def MeasureEq (M : ZFCModel.{0}) (U f g : M.obj) :=
  LargePred M U (fun a => M.app f a = M.app g a)

theorem support_large_both {k U : M.obj} (hk : M.Ordinal k) (hω : M.mem M.omega k)
    (complete : CompleteOn M k U) {P Q : M.obj → Prop} :
    LargePred M U P → LargePred M U Q → LargePred M U (fun a => P a ∧ Q a) := by
  rintro ⟨A,ha,p⟩ ⟨B,hb,q⟩
  obtain ⟨Z,hZ,za,zb⟩ := power_measure_inter hk hω complete ha hb
  exact ⟨Z,hZ,fun a az => ⟨p _ (za _ az),q _ (zb _ az)⟩⟩

theorem support_measure_compare {k B U α f g : M.obj}
    (hk : M.Ordinal k) (hω : M.mem M.omega k) (ord : M.Ordinal α)
    (dec : PowerDecision M B U) (complete : CompleteOn M k U)
    (scope : ∀ X, M.mem X U → M.sub X B) (fm : M.Map f B α) (gm : M.Map g B α) :
    MeasureEq M U f g ∨ MeasureLess M U f g ∨ MeasureLess M U g f := by
  obtain ⟨X,hX⟩ := M.cut B (push f (M.env g))
    (fun s => ∃ x y, M.atPair (s 1) (s 0) x ∧ M.atPair (s 2) (s 0) y ∧ x = y) (by sets16410)
  change ∀ a, M.mem a X ↔ M.mem a B ∧ ∃ x y, M.atPair f a x ∧ M.atPair g a y ∧ x = y at hX
  have eq a (ab : M.mem a B) : M.mem a X ↔ M.app f a = M.app g a := by
    rw [hX, and_iff_right ab]
    exact ⟨fun ⟨x,y,fx,gy,eq⟩ => (map_at fm fx).trans (eq.trans (map_at gm gy).symm),
      fun e => ⟨_,_,(fm.2 _ ab).2,(gm.2 _ ab).2,e⟩⟩
  obtain ⟨Y,hY⟩ := M.cut B (push f (M.env g))
    (fun s => ∃ x y, M.atPair (s 1) (s 0) x ∧ M.atPair (s 2) (s 0) y ∧ M.mem x y) (by sets16410)
  change ∀ a, M.mem a Y ↔ M.mem a B ∧ ∃ x y, M.atPair f a x ∧ M.atPair g a y ∧ M.mem x y at hY
  have lt a (ab : M.mem a B) : M.mem a Y ↔ M.mem (M.app f a) (M.app g a) := by
    rw [hY, and_iff_right ab]
    exact ⟨fun ⟨x,y,fx,gy,e⟩ => by rw [map_at fm fx,map_at gm gy]; exact e,
      fun e => ⟨_,_,(fm.2 _ ab).2,(gm.2 _ ab).2,e⟩⟩
  rcases dec X (fun a x => ((hX _).mp x).1) with x | ⟨A,am,p⟩
  · exact .inl ⟨X,x,fun a ha => (eq _ (scope _ x _ ha)).mp ha⟩
  rcases dec Y (fun a y => ((hY _).mp y).1) with y | ⟨A',am',p'⟩
  · exact .inr (.inl ⟨Y,y,fun a ha => (lt _ (scope _ y _ ha)).mp ha⟩)
  obtain ⟨Z,hZ,za,za'⟩ := power_measure_inter hk hω complete am am'
  refine .inr (.inr ⟨Z,hZ,fun a az => ?_⟩)
  have ab := scope _ hZ _ az
  rcases ord.2.2 _ _ (fm.2 _ ab).1 (gm.2 _ ab).1 with e|e|e
  · exact (p _ (za _ az) ((eq _ ab).mpr e)).elim
  · exact (p' _ (za' _ az) ((lt _ ab).mpr e)).elim
  · exact e

end IU13B1.Large
