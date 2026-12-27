import IU11121RecursiveCompareBase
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

theorem part_compare {H u : W.obj} {u' : W'.obj}
    (good : Good W (R.old L) T₁ U₁ H)
    (hn : V.mem n V.omega) (ht : V.mem t L)
    (sub : W.sub (R.old s) H) (edges : ∀ l, W.atPair C₁ (R.old n) l → W.mem l H)
    (ma : Matches R R' Q (W.app ρ₁ a₁) (W'.app ρ₂ a₂))
    (hw : W.mem x₁ d₁) (hw' : W'.mem x₂ d₂)
    (hu : W.mem u (R.old L)) (hv : W.mem v₁ d₁)
    (up : UpTo W C₁ (R.old n) (R.old s) (R.old m) u)
    (pv : Pattern W i₁ A₁ B₁ r₁ u (W.adjoin (R.old t) (R.old n)) v₁)
    (add : Add W.toSets (W.app ρ₁ v₁) (W.app ρ₁ x₁) (W.app ρ₁ a₁))
    (hu' : W'.mem u' (R'.old L)) (hv' : W'.mem v₂ d₂)
    (up' : UpTo W' C₂ (R'.old n) (R'.old s) (R'.old m) u')
    (pv' : Pattern W' i₂ A₂ B₂ r₂ u' (W'.adjoin (R'.old t) (R'.old n)) v₂)
    (add' : Add W'.toSets (W'.app ρ₂ v₂) (W'.app ρ₂ x₂) (W'.app ρ₂ a₂))
    (ha : W.mem a₁ d₁) :
    Matches R R' Q (W.app ρ₁ x₁) (W'.app ρ₂ x₂) := by
  obtain ⟨v,_,rfl⟩ := (R.membership _ _).mp hu
  obtain rfl := prefix_match sq eq.2.2 up up'
  have h := list.adjoin ht hn
  have ht₁ := (lift_mem R _ _).mpr h
  have ht₂ := (lift_mem R' _ _).mpr h
  rw [← lift_adjoin R] at pv
  rw [← lift_adjoin R'] at pv'
  have rv := rc.at_pattern ev.law.2.1 hu ht₁ hv pv
  have rv' := rc'.at_pattern ev'.law.2.1 hu' ht₂ hv' pv'
  have cmp := good _ _ hu ht₁ (fun z m => ((up _).mp m).elim (sub z) (fun h => edges _ h.2))
  have cut := ev.law.2.2.1.2.2.1
  have cut' := ev'.law.2.2.1.2.2.1
  have mv := (align mt rv rv' sq jk (cut _ hv) (cut' _ hv')).mp cmp
  exact match_difference sp cs sq mv ma (cut _ hv) (cut _ hw) (cut _ ha) (cut' _ hw') add add'

end
end IU11121.Spectra.Recursive
