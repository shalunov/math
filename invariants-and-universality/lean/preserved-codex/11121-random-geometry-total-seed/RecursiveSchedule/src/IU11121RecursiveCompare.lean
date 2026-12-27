import IU11121RecursiveCompareStep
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

variable (sp : Subproduct R R' p) (cs : CodeSupport R')
    (sq : ProdSet V.toSets V.omega V.omega Q)
    (list : Lists V L) (jk : ProdSet V.toSets J Q K)
    (eq : Identical R R' Q U A₁ B₁ C₁ A₂ B₂ C₂)
    (ev : Evaluation W i₁ b₁ μ₁ p₁ d₁ ρ₁ A₁ B₁ C₁ r₁)
    (ev' : Evaluation W' i₂ b₂ μ₂ p₂ d₂ ρ₂ A₂ B₂ C₂ r₂)
    (rc : Records W i₁ d₁ ρ₁ A₁ B₁ r₁ (R.old L) T₁)
    (rc' : Records W' i₂ d₂ ρ₂ A₂ B₂ r₂ (R'.old L) T₂)
    (mt : Matches R R' K U₁ T₂)

include sp cs sq list jk eq ev ev' rc rc' mt

theorem compare_root (hn : V.mem n V.omega)
    (row : W.atPair r₁ (R.old n) a₁) (row' : W'.atPair r₂ (R'.old n) a₂) :
    Matches R R' Q (W.app ρ₁ a₁) (W'.app ρ₂ a₂) := by
  have full := all_patterns (list.lift R) ev.rank ev.child
    (base_compare sp cs sq list jk eq ev ev' rc rc' mt)
    (step_compare sp cs sq list jk eq ev ev' rc rc' mt)
  have nn := list.adjoin list.empty hn
  have m := (lift_mem R _ _).mpr nn
  have m' := (lift_mem R' _ _).mpr nn
  have t := (lift_mem R _ _).mpr list.empty
  have t' := (lift_mem R' _ _).mpr list.empty
  obtain ⟨e,he,pe,re⟩ := rc _ _ m t
  obtain ⟨e',he',pe',re'⟩ := rc' _ _ m' t'
  have pr := ev.law.2.2.1
  have pr' := ev'.law.2.2.1
  have me := (align mt re re' sq jk (pr.2.2.1 _ he) (pr'.2.2.1 _ he')).mp
    (full _ _ m t (((list.lift R) _).mp m).1)
  rw [lift_adjoin,lift_empty] at pe pe'
  have aux {M : ZFCModel.{0}} {i b μ p d ρ A B C r a n e : M.obj}
      (v : Evaluation M i b μ p d ρ A B C r) (aR : M.atPair r n a) (em : M.mem e d)
      (pat : Pattern M i A B r (M.adjoin M.empty n) M.empty e) :
      Cut M.toSets (M.app ρ a) ∧ Add M.toSets (M.app ρ e) (M.app ρ a) (M.app ρ p) := by
    have prob := v.law.2.2.1
    have am := (v.sol.2.2 _ _ aR).1
    refine ⟨prob.2.2.1 _ am,(probability_diff prob prob.1.2.1 em
      ((M.laws.power_spec _ _).mp (prob.1.1 _ em)) ?_).2⟩
    intro z
    by_cases mz : M.mem z p
    · obtain ⟨x,y,hx,hy,rfl⟩ := (v.law.2.1.1 _).mp mz
      have clr (A x) : Clear M A M.empty x := fun _ m => (M.laws.empty_spec _ m).elim
      have av : Avoid M r M.empty x y := fun _ _ m => (M.laws.empty_spec _ m).elim
      change M.atPair a x y ↔ _ ∧ ¬ M.atPair e x y
      rw [pat _ _ hx hy,avoid_adjoin v.sol aR,and_iff_right mz,
        and_iff_right (And.intro (clr A x) (clr B y)),and_iff_right av,not_not]
    exact iff_of_false (fun h => mz ((M.laws.power_spec _ _).mp (prob.1.1 _ am) z h)) (fun h => mz h.1)
  obtain ⟨ca,ad⟩ := aux ev row he pe
  obtain ⟨ca',ad'⟩ := aux ev' row' he' pe'
  have fl := pr.2.2.1 _ pr.1.2.1
  have fl' := pr'.2.2.1 _ pr'.1.2.1
  exact match_difference sp cs sq me (match_full sq fl fl' pr.2.2.2.2.1 pr'.2.2.2.2.1)
    (pr.2.2.1 _ he) ca fl ca' ad ad'

end
end IU11121.Spectra.Recursive
