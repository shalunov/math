import IU11121RowsBorelHit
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
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

theorem fiber_compact {O : V.obj} (std : StandardApp V) (sp : Space V L Z)
    (sub : V.sub J L) (mu : V.Map u J V.two)
    (mf : V.Map F V.omega c) (loc : ∀ i, V.mem i V.omega → Local V L Z (V.app F i))
    (inc : Inc V.toSets F) (un : UnionSeq V.toSets F O)
    (free : ∀ i, V.mem i V.omega → ∃ w, V.mem w Z ∧ V.sub u w ∧ ¬ V.mem w (V.app F i)) :
    ∃ w, V.mem w Z ∧ V.sub u w ∧ ¬ V.mem w O := by
  obtain ⟨R,rel⟩ := V.relate V.omega Z (push u (V.env F))
    (fun z => V.sub (z 2) (z 1) ∧ ¬ V.mem (z 1) (V.app (z 3) (z 0))) (by solveTree11121 std)
  change V.Rel V.omega Z R (fun i w => V.sub u w ∧ ¬ V.mem w (V.app F i)) at rel
  obtain ⟨G,pf,cof⟩ := cofinal_ultra rel free
  obtain ⟨w,mw,sel⟩ := point sp pf
  have mapw := (sp _).mp mw
  refine ⟨w,mw,(graph_sub mu mapw sub).mpr ?_,?_⟩
  · intro i mi
    obtain ⟨D₀,md,agree⟩ := sel _ (sub _ mi)
    obtain ⟨_,t,_,_,mt,⟨ut,_⟩,td⟩ := cof _ md _ V.laws.infinity.1.1
    exact (agree t td).symm.trans (map_at ((sp _).mp mt) (ut _ (mu.2 _ mi).2))
  intro hit
  obtain ⟨i,mi,m⟩ := (un _).mp hit
  obtain ⟨_,K,fin,ctl⟩ := loc _ mi
  obtain ⟨D₀,md,agree⟩ := finite_test sp pf.1 mw sel fin
  obtain ⟨j,t,mj,le,mt,⟨_,no⟩,td⟩ := cof _ md _ (V.laws.infinity.1.2 _ mi)
  apply no
  apply inc_all mf inc mj (le _ ((V.mem_succ _ _).mpr (.inr rfl)))
  refine (ctl w t mw mt ?_).mp m
  intro k y mk
  have eq := agree _ td _ mk
  have mapt := (sp _).mp mt
  exact ⟨fun z => (eq.trans (map_at mapw z)) ▸ (mapt.2 _ (fin.1 _ mk)).2,
    fun z => (eq.symm.trans (map_at mapt z)) ▸ (mapw.2 _ (fin.1 _ mk)).2⟩

def ProjectSet (V : ZFCModel.{0}) (X A B : V.obj) :=
  ∀ u, V.mem u B ↔ V.mem u X ∧ ∃ w, V.mem w A ∧ V.sub u w

theorem project_set (V : ZFCModel.{0}) (X A : V.obj) : ∃ B, ProjectSet V X A B :=
  V.cut X (V.env A) (fun z => ∃ w, V.mem w (z 1) ∧ V.sub (z 0) w) (by sets16410)

end
end IU11121.Spectra.FreshRows
