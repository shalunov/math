import IU222HistoryLimit
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y : Real M → Real M} {T : N M → Real M → Prop}
  {i a b : N M}

theorem false_returns_null (ad : AD M) (p : Region M P) (x : SignalD M X)
    (y : SignalD M Y) (s : IsObserved P X Y) (t : ChoiceDef M T) (i b : N M) (l : 0 < a) :
    Vanishes (fun r => P r ∧ ¬T i r ∧ Often (Predicts P X Y T i a b) r) := by
  let U := Predicts P X Y T i a b
  let Q := fun r => P r ∧ ¬T i r ∧ Often U r
  have u : ChoiceDef M U := fun j r =>
    predictsD p x y t (Num.const _) (Num.const _) (Num.const _) j r
  have v : Region M (T i) := fun r => t (Num.const _) r
  have q : Region M Q := fun r => (p r).and ((v r).neg.and (oftenD u r))
  have z : Weigh Q (fun _ => True) (T i) a b := by
    apply history_weigh ad p x y s (fun r => sureD r) v u (predicts_adapted _ _ _ _ _ _ _)
      q (fun _ h => ⟨h.1,h.2.2⟩)
    intro w B g k f
    simp only [Weigh,and_true]
    have m := k
    rw [canonical_history] at m
    apply posterior_lower ad p x y t g m
    intro r h
    have c := f r h
    unfold U Predicts at c
    rwa [history_word (k.1 r h).2] at c
  simp only [Weigh,and_true] at z
  have h : Region M (fun r => Q r ∧ T i r) := fun r => (q r).and (v r)
  have e : Vanishes (fun r => Q r ∧ T i r) := by
    intro k
    exact (true_returns_null ad p x y s t i (next 0) k).sub
      fun _ f => (f.1.2.1 f.2).elim
  apply byContradiction
  intro no
  obtain ⟨m,j⟩ := units_grow q no 0 b
  have g := ll (wt_monoL _ (Sle.mpr l)) (massLE_def.mp z (plus 0 m))
  rw [(units_null h).mp e,← show (1:N M) = S 0 from rfl,wt_comm 1,wt_one,wt_one] at g
  exact nlt g j

end IU222FO.Decode
