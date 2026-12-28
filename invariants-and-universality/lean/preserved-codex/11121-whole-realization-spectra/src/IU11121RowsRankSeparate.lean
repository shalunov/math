import IU11121RowsRankStep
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


theorem rank_separators (sig : Sigma V.toSets S c) (codes : OrderCodes V S c z F J)
    (ma : V.mem a V.omegaOne) (mn : V.mem n V.omega) :
    ∃ t, V.mem t c ∧ RankBand V F z n a t := by
  obtain ⟨B,hB⟩ := V.cut V.omegaOne (push V.omega (push c (push F (V.env z))))
    (fun s => ¬ ∀ j, V.mem j (s 1) →
      ∃ t, V.mem t (s 2) ∧ RankBand V (s 3) (s 4) j (s 0) t)
    (by unfold RankBand; int16410)
  change ∀ d, V.mem d B ↔ V.mem d V.omegaOne ∧
    ¬ ∀ j, V.mem j V.omega → ∃ t, V.mem t c ∧ RankBand V F z j d t at hB
  by_contra bad
  obtain ⟨d,md,first⟩ := V.laws.foundation B
    (nonempty_set ((hB _).mpr ⟨ma,fun good => bad (good _ mn)⟩))
  obtain ⟨dw,fail⟩ := (hB d).mp md
  apply fail
  intro i mi
  obtain ⟨R,hR⟩ := V.relate d c (push F (push z (V.env i)))
    (fun s => ∃ l, l = V.succ (s 0) ∧ RankBand V (s 2) (s 3) (s 4) l (s 1))
    (by apply D.some;apply D.both; exact D.succEq V 0 1; unfold RankBand;int16410)
  obtain ⟨g,mg,ev⟩ := select hR (by
    intro e me
    have ew := (one_ord V).1 _ dw _ me
    have ih : ∀ j, V.mem j V.omega → ∃ t, V.mem t c ∧ RankBand V F z j e t := by
      by_contra no
      exact first e me ((hB _).mpr ⟨ew,no⟩)
    obtain ⟨t,mt,ht⟩ := rank_step sig codes ew mi ih
    exact ⟨t,mt,_,rfl,ht⟩)
  obtain ⟨t,mt,un⟩ := small_cup sig (below_one dw) mg
  refine ⟨_,mt,(rank_band_iff codes mi).mpr ?_⟩
  intro j mj
  have read (e) (me : V.mem e d) :
      V.mem (V.app z j) (V.app g e) ↔ V.mem (V.app (V.app F j) i) (V.succ e) := by
    obtain ⟨_,rfl,h⟩ := ev e me
    exact (rank_band_iff codes mi).mp h _ mj
  rw [un]
  constructor
  · rintro ⟨e,me,m⟩
    rcases (V.mem_succ _ _).mp ((read e me).mp m) with lt|eq
    · exact (one_ord V).2.1 _ dw _ me _ lt
    exact eq.symm ▸ me
  intro m
  exact ⟨_,m,(read _ m).mpr ((V.mem_succ _ _).mpr (.inr rfl))⟩

theorem codes_unequal (sig : Sigma V.toSets S c) (codes : OrderCodes V S c z F J)
    (mb : V.mem b V.omegaOne) (ab : V.mem a b) : V.app z a ≠ V.app z b := by
  have ma := (one_ord V).1 _ mb _ ab
  obtain ⟨n,mn,eq⟩ := (codes.1.2 _ mb).2 b ((V.mem_succ _ _).mpr (.inr rfl))
  obtain ⟨t,_,ht⟩ := rank_separators sig codes (next_countable ma) mn
  have obs := (rank_band_iff codes mn).mp ht
  intro same
  have hit := (obs _ ma).mpr (((codes.1.2 _ ma).1.2 _ mn).1)
  rw [same,obs _ mb,eq,V.mem_succ] at hit
  rcases hit with lt|rfl
  · exact not_self V _ ((one_ord V).2.1 _ mb _ ab _ lt)
  exact not_self V _ ab

theorem codes_injective (sig : Sigma V.toSets S c) (codes : OrderCodes V S c z F J) :
    V.InjOn z V.omegaOne := by
  intro a b ma mb eq
  rcases (one_ord V).2.2 _ _ ma mb with e|h|h
  · exact e
  · exact (codes_unequal sig codes mb h eq).elim
  exact (codes_unequal sig codes ma h eq.symm).elim

end
end IU11121.Spectra.FreshRows
