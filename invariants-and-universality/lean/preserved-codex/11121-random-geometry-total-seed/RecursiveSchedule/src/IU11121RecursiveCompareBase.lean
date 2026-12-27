import IU11121RecursiveAlign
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

theorem base_compare (t) (ht : W.mem t (R.old L)) : Same W T₁ U₁ W.empty t := by
  obtain ⟨t,h,rfl⟩ := (R.membership _ _).mp ht
  have ht' := (lift_mem R' _ _).mpr h
  have ft := ((list.lift R _).mp ht)
  have ft' := ((list.lift R' _).mp ht')
  obtain ⟨a,a',ha,ha',ga,ga',ma⟩ := guard_match sp cs sq ev.law.1 ev'.law.1
    ev.ra ev'.ra eq.1 ft ft'
  obtain ⟨b,b',hb,hb',gb,gb',mb⟩ := guard_match sp cs sq ev.law.1 ev'.law.1
    ev.rb ev'.rb eq.2.1 ft ft'
  obtain ⟨w,hw⟩ := W.cartesian a b
  obtain ⟨w',hw'⟩ := W'.cartesian a' b'
  have mw := ev.law.2.1.2.2.1 _ ⟨_,_,ha,hb,hw⟩
  have mw' := ev'.law.2.1.2.2.1 _ ⟨_,_,ha',hb',hw'⟩
  have rw' := rc.at_pattern ev.law.2.1 (list.lift R).empty ht mw (guard_pattern ga gb hw)
  have rw'' := rc'.at_pattern ev'.law.2.1 (list.lift R').empty ht' mw' (guard_pattern ga' gb' hw')
  have m := match_product sq ma mb (ev.law.2.2.2.1 _ _ _ ha hb hw) (ev'.law.2.2.2.1 _ _ _ ha' hb' hw')
  rw [← lift_empty R] at rw' ⊢
  rw [← lift_empty R'] at rw''
  exact (align mt rw' rw'' sq jk (ev.law.2.2.1.2.2.1 _ mw)
    (ev'.law.2.2.1.2.2.1 _ mw')).mpr m

end
end IU11121.Spectra.Recursive
