import IU11121RowsThreshold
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


def LowerSet (V : ZFCModel.{0}) (i e : V.obj) :=
  ∀ x y, V.mem x i → V.mem y e → V.sub x y → V.mem x e

theorem nested (bi : BorelI V.toSets i b) (ma : V.mem a b) (me : V.mem e b)
    (da : LowerSet V i a) (de : LowerSet V i e) : V.sub a e ∨ V.sub e a := by
  by_cases sub : V.sub a e
  · exact .inl sub
  right
  unfold Sets.sub at sub
  obtain ⟨x,mx,no⟩ := not_forall.mp sub |>.imp fun _ => not_imp.mp
  intro y my
  obtain ⟨_,_,inside⟩ := bi.1
  have hx := (V.laws.power_spec _ _).mp (bi.2.1.1 _ ma) _ mx
  have hy := (V.laws.power_spec _ _).mp (bi.2.1.1 _ me) _ my
  exact da y x hy mx ((cut_total ((inside _).mp hy).1 ((inside _).mp hx).1).resolve_right
    (fun xy => no (de _ _ hx my xy)))

def Combine (V : ZFCModel.{0}) (u : V.obj) (P Q : Prop) :=
  (u = V.empty → P ∧ Q) ∧ (u ≠ V.empty → P ∨ Q)

theorem combine_nested (lb : Leb V.toSets i b μ) (ma : V.mem a b) (me : V.mem e b)
    (da : LowerSet V i a) (de : LowerSet V i e) (u : V.obj) :
    ∃ w, V.mem w b ∧ LowerSet V i w ∧
      (∀ z, V.mem z w ↔ Combine V u (V.mem z a) (V.mem z e)) ∧
      ∀ z, V.mem z (V.app μ w) ↔ Combine V u (V.mem z (V.app μ a)) (V.mem z (V.app μ e)) := by
  rcases nested lb.1 ma me da de with sub|sub
  · have sm := IU11122.measure_mono lb.2.1 ma me sub
    by_cases h : u = V.empty
    · refine ⟨a,ma,da,fun z => ?_,fun z => ?_⟩
      · unfold Combine;have := sub z;tauto
      · unfold Combine;have := sm z;tauto
    refine ⟨e,me,de,fun z => ?_,fun z => ?_⟩
    · unfold Combine;have := sub z;tauto
    · unfold Combine;have := sm z;tauto
  have sm := IU11122.measure_mono lb.2.1 me ma sub
  by_cases h : u = V.empty
  · refine ⟨e,me,de,fun z => ?_,fun z => ?_⟩
    · unfold Combine;have := sub z;tauto
    · unfold Combine;have := sm z;tauto
  refine ⟨a,ma,da,fun z => ?_,fun z => ?_⟩
  · unfold Combine;have := sub z;tauto
  · unfold Combine;have := sm z;tauto

def FoldTest (V : ZFCModel.{0}) (empty u T s z : V.obj) :=
  (u = empty → ∀ j, V.mem j s → V.atPair T j z) ∧
  (u ≠ empty → ∃ j, V.mem j s ∧ V.atPair T j z)

theorem fold_step (V : ZFCModel.{0}) (u T s z j : V.obj) :
    FoldTest V V.empty u T (V.adjoin s j) z ↔
      Combine V u (FoldTest V V.empty u T s z) (V.atPair T j z) := by
  have yes : (∀ i, V.mem i (V.adjoin s j) → V.atPair T i z) ↔
      (∀ i, V.mem i s → V.atPair T i z) ∧ V.atPair T j z :=
    ⟨fun h => ⟨fun i m => h _ ((V.adjoin_iff _ _ _).mpr (.inl m)),
       h _ ((V.adjoin_iff _ _ _).mpr (.inr rfl))⟩,
      fun h i m => ((V.adjoin_iff _ _ _).mp m).elim (h.1 i) (fun e => e.symm ▸ h.2)⟩
  have no : (∃ i, V.mem i (V.adjoin s j) ∧ V.atPair T i z) ↔
      (∃ i, V.mem i s ∧ V.atPair T i z) ∨ V.atPair T j z := by
    constructor
    · rintro ⟨i,m,p⟩
      exact ((V.adjoin_iff _ _ _).mp m).elim (fun h => .inl ⟨i,h,p⟩) (fun e => .inr (e ▸ p))
    rintro (⟨i,m,p⟩|p)
    · exact ⟨i,(V.adjoin_iff _ _ _).mpr (.inl m),p⟩
    exact ⟨j,(V.adjoin_iff _ _ _).mpr (.inr rfl),p⟩
  unfold FoldTest Combine
  rw [yes,no]
  by_cases h : u = V.empty <;> simp [h]

end
end IU11121.Spectra.FreshRows
