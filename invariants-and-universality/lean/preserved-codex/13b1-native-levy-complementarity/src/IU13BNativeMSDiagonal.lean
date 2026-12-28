import IU13BNativeMSAllComplete

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
variable {M : ZFCModel.{0}}

theorem normal_measure_diagonal {k U F : M.obj} (hU : Ultra M k U)
    (norm : NormalMeasure M k U) (hk : M.Ordinal k) (hω : M.mem M.omega k) (fm : M.Map F k U) :
    ∃ D, M.mem D U ∧ ∀ a, M.mem a D → ∀ i, M.mem i a → M.mem a (M.app F i) := by
  classical
  obtain ⟨D,d⟩ := M.cut k (M.env F)
    (fun q => ∀ i, M.mem i (q 0) → ∃ X, M.atPair (q 1) i X ∧ M.mem (q 0) X) (by sets16410)
  change ∀ a, M.mem a D ↔ M.mem a k ∧ ∀ i, M.mem i a →
    ∃ X, M.atPair F i X ∧ M.mem a X at d
  rcases hU.decide D (fun a h => ((d a).mp h).1) with yes|⟨C,hC,bad⟩
  · exact ⟨D,yes,fun a ha i hi => by
      obtain ⟨X,p,m⟩ := ((d a).mp ha).2 _ hi
      exact (map_at fm p).symm ▸ m⟩
  · have bad_event a (ha : M.mem a C) : ∃ i, M.mem i a ∧
        ∀ X, M.atPair F i X → ¬M.mem a X := by
      have na : ¬∀ i, M.mem i a → ∃ X, M.atPair F i X ∧ M.mem a X :=
        fun p => bad _ ha ((d _).mpr ⟨hU.sets _ hC _ ha,p⟩)
      push Not at na
      exact na
    obtain ⟨R,r⟩ := M.relate k k (push C (push F (M.env M.empty)))
      (fun q => (M.mem (q 0) (q 2) ∧ M.mem (q 1) (q 0) ∧
        ∀ X, M.atPair (q 3) (q 1) X → ¬M.mem (q 0) X) ∨
        (¬M.mem (q 0) (q 2) ∧ q 1 = q 4)) (by sets16410)
    change M.Rel k k R (fun a i =>
      (M.mem a C ∧ M.mem i a ∧ ∀ X, M.atPair F i X → ¬M.mem a X) ∨
        (¬M.mem a C ∧ i = M.empty)) at r
    have zerok : M.mem M.empty k := hk.1 _ hω _ M.laws.infinity.1.1
    obtain ⟨G,gm,g⟩ := select r (fun a ak => by
      by_cases q : M.mem a C
      · obtain ⟨i,ia,ic⟩ := bad_event a q
        exact ⟨i,hk.1 _ ak _ ia,.inl ⟨q,ia,ic⟩⟩
      · exact ⟨_,zerok,.inr ⟨q,rfl⟩⟩)
    have reg : LargePred M U (fun a => M.mem (M.app G a) a) :=
      ⟨C,hC,fun a ha => ((g _ (hU.sets _ hC _ ha)).resolve_right (fun h => h.1 ha)).2.1⟩
    obtain ⟨i,ik,B,hB,b⟩ := norm _ gm reg
    have fi := fm.2 _ ik
    obtain ⟨Y,hY,yc,yb⟩ := hU.inter _ _ hC hB
    obtain ⟨Z,hZ,zy,zf⟩ := hU.inter _ _ hY fi.1
    obtain ⟨a,ha,_⟩ := hU.free _ hZ M.empty
    have ac := yc _ (zy _ ha)
    have gread := ((g _ (hU.sets _ hC _ ac)).resolve_right (fun h => h.1 ac)).2.2
    have eq := b _ (yb _ (zy _ ha))
    exact (gread _ (eq.symm ▸ fi.2) (zf _ ha)).elim

end IU13B1.Large
