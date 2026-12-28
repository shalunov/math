import IU11121RowsLensTests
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


variable {x' b' c' f' g' L' U' I' X' Y' B' μ' : W.obj}
variable {c₀ f₀ b₁ c₁ f₁ g₁ r₁ : V.obj}
variable (R : RandomOver V W k) (P₀ : Data V R.bits R.space R.events c₀ f₀ R.ν)
  (P : Data V j x b c f g)
include P₀ P

theorem view_avoids {H' : W'.obj}
    (ps : PlaneSample V j x b g i B μ t D z ρ) (law : Law V i B μ t D ρ)
    (sp : Subproduct R R' p) (codes : CodeSupport R')
    (sq : ProdSet V.toSets V.omega V.omega Q) (sub : W'.sub H' (R'.old Q))
    (ls : Lens V R.bits R.space j x h w)
    (sb : V.sub s R.bits) (outside : Disjoint V.toSets R'.bits s)
    (inside : ∀ n, V.mem n j → V.mem (V.app h n) s) (ma : V.Map A V.omega D)
    (safe : ∀ a : IU11121.ProductSpace.N V, ∀ u d, FiniteSubset V.toSets u V.omega → Cup V u A d →
      (∀ n, V.mem n u → W'.mem (R'.old (V.ordered a.val n)) H') →
      ¬ V.mem (frac 1 (a+1+1)) (V.app ρ d)) :
    ∃ a, V.mem a V.omega ∧ ∀ n, V.mem n V.omega → W'.mem (R'.old (V.ordered a n)) H' →
      ∃ r, PointTest R j x b z ρ h (V.app A n) r ∧ ¬ W.mem (R.old r) R.G := by
  obtain ⟨F,mF,read,cup,ctrl⟩ := view_tests R P₀ P ps ls inside ma
  obtain ⟨D₀,mD,wt⟩ := thin_planes law
  obtain ⟨r,mr,br,_,cr⟩ := view_tests R P₀ P ps ls inside mD
  obtain ⟨L,hL,small⟩ := list_prefix V
  obtain ⟨q,T,mq,oq,mT,ev⟩ := bank_input codes sq sub
  have empty : V.sub V.empty R.bits := fun _ m => (V.laws.empty_spec _ m).elim
  obtain ⟨Z,hZ,ind⟩ := independent P₀ sp empty (controls_space V _ _) sb
    (fun _ m => (V.laws.empty_spec _ m).elim) outside
  obtain ⟨E,mE⟩ := V.map_space V.omega R.events
  obtain ⟨K,mK,eq⟩ := fixed_map ((mE F).mpr mF) V.omega
  obtain ⟨a,m,avoid⟩ := projection_avoid (R := R) (S' := R') (mono_data P₀) (plus_data V) hL sq
    sp.2.2.2.1 (fun d u hd pre => (sp.2.2.2.2.2 _ _ hd pre).2)
    mq oq mT ev mK mr (fun _ m => (mE _).mp (mK.2 _ m).1)
    (fun u => by
      obtain ⟨a,ma',no⟩ := vanishing wt u
      exact ⟨a,ma',by rw [(br _ ma').2.1];exact no⟩)
    (fun a m => (hZ _).mpr ⟨(mr.2 _ m).1,cr _ m⟩)
    (by
      intro a u d m l cu
      rw [eq _ m] at cu
      exact (hZ d).mpr (supported_cup P₀ mF ctrl (hL.inside u l) cu))
    ind (by
      intro a u m l cov d cu
      rw [eq _ m] at cu
      have fin := (small _).mp l
      obtain ⟨v,mv,c,e⟩ := cup _ _ fin.1 cu
      rw [e,(br _ m).2.1]
      let a' : IU11121.ProductSpace.N V := ⟨a,m⟩
      exact fraction_cap IU11121.ProductSpace.N.one_pos
        (IU11121.ProductSpace.N.one_pos.trans (gap_next a'))
        (law.2.2.1.2.2.1 _ mv) (wt a') (safe a' u v fin c cov))
  rw [eq _ m] at avoid
  exact ⟨_,m,fun _ mn hit => ⟨_,read _ mn,avoid _ mn hit⟩⟩

end
end IU11121.Spectra.FreshRows
