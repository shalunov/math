import IU11121RowsPrediction
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}

def Witness (V : ZFCModel.{0}) (f A B C n j x y v : V.obj) :=
  (∃ q, V.atPair f j q ∧ ((V.atPair A n q ∧ ¬ V.mem q x) ∨
                           (V.atPair B n q ∧ ¬ V.mem q y))) ∨
  (V.atPair C n j ∧ V.mem j v)

def Bounded (V : ZFCModel.{0}) (G f A B C : V.obj) :=
  ∀ n, V.mem n V.omega → ∃ b, V.mem b V.omega ∧
    ∀ x y v, V.atPair G x y → Truth V A B C x y v → ¬ V.mem n v →
      ∃ j, V.mem j b ∧ Witness V f A B C n j x y v

theorem failure (mf : V.Map f V.omega Q) (onto : V.Onto f V.omega Q) (cube : ProdSet V.toSets V.omega Q U)
    (sa : V.sub A U) (sb : V.sub B U) (tv : Truth V A B C x y v) (mn : V.mem n V.omega) :
    ¬ V.mem n v ↔ ∃ j, V.mem j V.omega ∧ Witness V f A B C n j x y v := by
  rw [tv.2 _ mn,not_not]
  constructor
  · rintro (⟨q,h,m⟩|⟨q,h,m⟩|⟨j,h,m⟩)
    · obtain ⟨j,mj,rfl⟩ := onto q ((prod_mem cube).mp (sa _ h)).2
      exact ⟨j,mj,.inl ⟨_,(mf.2 _ mj).2,.inl ⟨h,m⟩⟩⟩
    · obtain ⟨j,mj,rfl⟩ := onto q ((prod_mem cube).mp (sb _ h)).2
      exact ⟨j,mj,.inl ⟨_,(mf.2 _ mj).2,.inr ⟨h,m⟩⟩⟩
    exact ⟨j,tv.1 _ m,.inr ⟨h,m⟩⟩
  rintro ⟨j,_,⟨q,_,h|h⟩|h⟩
  · exact .inl ⟨q,h⟩
  · exact .inr (.inl ⟨q,h⟩)
  exact .inr (.inr ⟨j,h⟩)

theorem onto_lift (R : RandomOver V W k) (mf : V.Map f V.omega Q)
    (onto : V.Onto f V.omega Q) : W.Onto (R.old f) W.omega (R.old Q) := by
  intro y hy
  obtain ⟨a,ma,rfl⟩ := (R.membership _ _).mp hy
  obtain ⟨n,mn,rfl⟩ := onto a ma
  exact ⟨_,(old_nat R _).mpr mn,(lift_map R mf).2 _ mn⟩

theorem witness_match (mf : V.Map f V.omega Q)
    (eq : Identical R R' Q U A₁ B₁ C₁ A₂ B₂ C₂) (hd : V.mem d V.omega)
    (nx : Near R R' f d x₁ x₂) (ny : Near R R' f d y₁ y₂) (mj : V.mem j d)
    (child : W.atPair C₁ (R.old n) (R.old j) →
       (W.mem (R.old j) v₁ ↔ W'.mem (R'.old j) v₂)) :
    Witness W (R.old f) A₁ B₁ C₁ (R.old n) (R.old j) x₁ y₁ v₁ ↔
    Witness W' (R'.old f) A₂ B₂ C₂ (R'.old n) (R'.old j) x₂ y₂ v₂ := by
  have m := V.omega_ord.1 _ hd _ mj
  have a := (mf.2 _ m).2
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨q,e,h⟩
      rw [← map_at (lift_map R mf).1 e,(lift_map R mf).2 _ m,
        eq.1.edge,eq.2.1.edge,nx _ mj,ny _ mj] at h
      exact ⟨_,(lift_edge R' _ _ _).mpr a,h⟩
    rintro ⟨q,e,h⟩
    rw [← map_at (lift_map R' mf).1 e,(lift_map R' mf).2 _ m,
      ← eq.1.edge,← eq.2.1.edge,← nx _ mj,← ny _ mj] at h
    exact ⟨_,(lift_edge R _ _ _).mpr a,h⟩
  rw [← eq.2.2.edge]
  exact and_congr_right child

end
end IU11121.Spectra.FreshRows
