import IU11121RowsDecisionRoots
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}

def CoordinateStable (V : ZFCModel.{0}) (G q u : V.obj) :=
  ∃ A, V.mem A G ∧ ∀ p, V.mem p A → ∀ i, V.mem i u → (V.mem i p ↔ V.mem i q)

theorem finite_stable (pf : Ultra V X G)
    (single : ∀ i, V.mem i J → ∃ A, V.mem A G ∧
      ∀ p, V.mem p A → (V.mem i p ↔ V.mem i q))
    (fin : FiniteSubset V.toSets u J) : CoordinateStable V G q u := by
  obtain ⟨B,rd⟩ := V.cut (V.power J) (push G (V.env q))
    (fun z => CoordinateStable V (z 1) (z 2) (z 0)) (by unfold CoordinateStable;sets16410)
  have read (t) : V.mem t B ↔ V.sub t J ∧ CoordinateStable V G q t :=
    (rd t).trans (and_congr (V.laws.power_spec _ _) Iff.rfl)
  apply ((read _).mp (finite_induction B ?_ ?_ fin)).2
  · exact (read _).mpr ⟨fun _ h => (V.laws.empty_spec _ h).elim,X,pf.1.1,fun _ _ _ h =>
      (V.laws.empty_spec _ h).elim⟩
  intro t i ft mi _ mt
  obtain ⟨_,A,ag,aa⟩ := (read _).mp mt
  obtain ⟨C,cg,cc⟩ := single _ mi
  obtain ⟨D,dd⟩ := Forcing.intersection V.laws A C
  have dg := pf.1.2.2 _ _ D ag cg (fun _ h => (pf.1.2.1 _ ag).1 _ ((dd _).mp h).1)
    (fun _ x y => (dd _).mpr ⟨x,y⟩)
  apply (read _).mpr
  refine ⟨fun _ h => ((V.adjoin_iff _ _ _).mp h).elim (ft.1 _) (fun e => e.symm ▸ mi),D,dg,?_⟩
  intro p mp j mj
  obtain ⟨ap,cp⟩ := (dd _).mp mp
  rcases (V.adjoin_iff _ _ _).mp mj with m|rfl
  · exact aa _ ap _ m
  exact cc _ cp

theorem cluster_subset (pf : Ultra V X G) (J : V.obj) :
    ∃ q, V.sub q J ∧ ∀ u, FiniteSubset V.toSets u J → CoordinateStable V G q u := by
  obtain ⟨q,hq⟩ := V.cut J (V.env G)
    (fun z => ∃ A, V.mem A (z 1) ∧ ∀ p, V.mem p A → V.mem (z 0) p) (by sets16410)
  refine ⟨q,fun _ h => ((hq _).mp h).1,fun _ h => finite_stable pf ?_ h⟩
  intro i mi
  by_cases iq : V.mem i q
  · obtain ⟨A,ag,k⟩ := ((hq _).mp iq).2
    exact ⟨A,ag,fun _ h => iff_of_true (k _ h) iq⟩
  obtain ⟨A,ha⟩ := V.cut X (V.env i) (fun z => V.mem (z 1) (z 0)) (by sets16410)
  obtain ⟨B,hb⟩ := V.cut X (V.env i) (fun z => ¬V.mem (z 1) (z 0)) (by sets16410)
  rcases ultra_split pf (show V.sub A X from fun _ h => ((ha _).mp h).1)
    (show V.sub B X from fun _ h => ((hb _).mp h).1)
    (fun p mp => (Classical.em (V.mem i p)).imp (fun h => (ha _).mpr ⟨mp,h⟩)
      (fun h => (hb _).mpr ⟨mp,h⟩)) with ag|bg
  · exact (iq ((hq _).mpr ⟨mi,A,ag,fun _ h => ((ha _).mp h).2⟩)).elim
  exact ⟨B,bg,fun _ h => iff_of_false ((hb _).mp h).2 iq⟩

end
end IU11121.Spectra.FreshRows
