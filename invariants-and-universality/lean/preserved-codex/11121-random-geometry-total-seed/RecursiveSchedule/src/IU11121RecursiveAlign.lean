import IU11121RecursiveExpand
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {a₁ i₁ t₁ A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
         {a₂ i₂ t₂ A₂ B₂ C₂ x₂ y₂ v₂ : W'.obj}
variable {z₁ : W.obj} {z₂ : W'.obj}
variable {b₁ μ₁ p₁ d₁ ρ₁ r₁ T₁ U₁ s₁ f₁ e₁ : W.obj}
         {b₂ μ₂ p₂ d₂ ρ₂ r₂ T₂ s₂ f₂ e₂ : W'.obj}

/-- The full model can compare the two tables on all finite patterns
using its own first-order equality test on sections of the two tables. -/
theorem align (mt : Matches R R' K U₁ T₂)
    (h : RecordAt W T₁ ρ₁ (R.old s) (R.old t) a₁)
    (h' : RecordAt W' T₂ ρ₂ (R'.old s) (R'.old t) a₂)
    (sq : ProdSet V.toSets V.omega V.omega Q)
    (j : ProdSet V.toSets J Q K)
    (ca : Cut W.toSets (W.app ρ₁ a₁)) (ca' : Cut W'.toSets (W'.app ρ₂ a₂)) :
    Same W T₁ U₁ (R.old s) (R.old t) ↔
      Matches R R' Q (W.app ρ₁ a₁) (W'.app ρ₂ a₂) := by
  have eq (q) : W.atPair U₁ (W.ordered (R.old s) (R.old t)) (R.old q) ↔
      W'.mem (R'.old q) (W'.app ρ₂ a₂) := by
    rw [← h',← lift_ordered R,← lift_ordered R',mt.edge]
  constructor
  · intro same
    exact ⟨cut_base sq ca,cut_base sq ca',fun q =>
      (h _).symm.trans ((same _).trans (eq q))⟩
  intro ma q
  rw [h]
  constructor
  · intro m
    obtain ⟨z,_,rfl⟩ := (R.membership _ _).mp (ma.1 _ m)
    exact (eq _).mpr ((ma.2.2 z).mp m)
  intro m
  obtain ⟨_,z,_,_,_,rfl⟩ := components R j mt.1 m
  exact (ma.2.2 z).mpr ((eq z).mp m)

theorem prefix_match (sq : ProdSet V.toSets V.omega V.omega Q)
    (mc : Matches R R' Q C₁ C₂)
    (u : UpTo W C₁ (R.old n) (R.old s) (R.old m) (R.old t))
    (u' : UpTo W' C₂ (R'.old n) (R'.old s) (R'.old m) t₂) :
    R'.old t = t₂ := by
  have eq (z) : W'.mem (R'.old z) (R'.old t) ↔ W'.mem (R'.old z) t₂ := by
    rw [lift_mem,← lift_mem R t z,u,u',lift_mem,lift_mem,lift_mem,lift_mem,mc.edge]
  apply W'.laws.ext
  intro z
  constructor
  · intro h
    obtain ⟨_,_,rfl⟩ := (R'.membership _ _).mp h
    exact (eq _).mp h
  intro h
  rcases (u' _).mp h with mem|⟨_,edge⟩
  · obtain ⟨_,_,rfl⟩ := (R'.membership _ _).mp mem
    exact (eq _).mpr h
  obtain ⟨_,_,_,_,_,rfl⟩ := components R' sq mc.2.1 edge
  exact (eq _).mpr h

theorem peak_match (sq : ProdSet V.toSets V.omega V.omega Q)
    (ma : Matches R R' U A₁ A₂)
    (pk : Peak W A₁ (R.old t) x₁) (pk' : Peak W' A₂ (R'.old t) x₂)
    (cx : Cut W.toSets x₁) (cx' : Cut W'.toSets x₂) : Matches R R' Q x₁ x₂ := by
  refine ⟨cut_base sq cx,cut_base sq cx',?_⟩
  intro q
  rw [pk,pk']
  constructor
  · rintro ⟨n,hn,e⟩
    obtain ⟨_,h,rfl⟩ := (R.membership _ _).mp hn
    exact ⟨_,(lift_mem R' _ _).mpr h,(ma.edge _ _).mp e⟩
  rintro ⟨n,hn,e⟩
  obtain ⟨_,h,rfl⟩ := (R'.membership _ _).mp hn
  exact ⟨_,(lift_mem R _ _).mpr h,(ma.edge _ _).mpr e⟩

theorem guard_match (sp : Subproduct R R' p) (cs : CodeSupport R')
    (sq : ProdSet V.toSets V.omega V.omega Q)
    (lb : Leb W.toSets i₁ b₁ μ₁) (lb' : Leb W'.toSets i₂ b₂ μ₂)
    (ra : Rays W i₁ A₁) (ra' : Rays W' i₂ A₂)
    (ma : Matches R R' U A₁ A₂)
    (fin : FiniteSubset W.toSets (R.old t) W.omega)
    (fin' : FiniteSubset W'.toSets (R'.old t) W'.omega) :
    ∃ a a', W.mem a b₁ ∧ W'.mem a' b₂ ∧
      (∀ x, W.mem x i₁ → (W.mem x a ↔ Clear W A₁ (R.old t) x)) ∧
      (∀ x, W'.mem x i₂ → (W'.mem x a' ↔ Clear W' A₂ (R'.old t) x)) ∧
      Matches R R' Q (W.app μ₁ a) (W'.app μ₂ a') := by
  obtain ⟨_,m,pk⟩ := peak ra lb.1.1 fin
  obtain ⟨_,m',pk'⟩ := peak ra' lb'.1.1 fin'
  obtain ⟨a,ha,g,c,add⟩ := guard lb m pk
  obtain ⟨a',ha',g',c',add'⟩ := guard lb' m' pk'
  have pr := lb.2.1
  have pr' := lb'.2.1
  have full := pr.2.2.1 _ pr.1.2.1
  have full' := pr'.2.2.1 _ pr'.1.2.1
  exact ⟨a,a',ha,ha',g,g',match_difference sp cs sq (peak_match sq ma pk pk' c c')
    (match_full sq full full' pr.2.2.2.2.1 pr'.2.2.2.2.1)
    c (pr.2.2.1 _ ha) full (pr'.2.2.1 _ ha') add add'⟩

end
end IU11121.Spectra.Recursive
