import IU222RepeatedHistory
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

def Predicts (P : Real M → Prop) (X Y : Real M → Real M) (T : N M → Real M → Prop)
    (i a b j : N M) (r : Real M) :=
  EventuallyAbove P X Y T i (Cyl (X r) j) a b (Y r)

theorem predictsD (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (t : ChoiceDef M T)
    {i a b j : Γ → N M} {r : Γ → Real M} (z : Num A i) (u : Num A a) (v : Num A b)
    (l : Num A j) (g : RV A r) : D A (fun h => Predicts P X Y T (i h) (a h) (b h) (j h) (r h)) :=
  aboveD p x y t z (cylD (x g) l) u v (y g)

theorem predicts_adapted (P : Real M → Prop) (X Y : Real M → Real M)
    (T : N M → Real M → Prop) (i a b : N M) : Adapted P X Y (Predicts P X Y T i a b) := by
  intro j r s _ _ e l
  rw [Predicts,Predicts,e,cyl_eq l]

theorem history_word {w : N M} {s : Real M} (v : InCyl s w) :
    Cyl s (lo w) = Cyl (unword w) (lo w) := cyl_eq (v.same (unword_cyl w))

theorem canonical_history (P : Real M → Prop) (X : Real M → Real M) (w : N M) :
    History P X w = History P X (Cyl (unword w) (lo w)) := by
  funext r
  apply propext
  apply and_congr_right
  intro _
  refine ⟨fun v => ?_,fun v => (unword_cyl w).transfer (agreeCyl v)⟩
  rw [← history_word v]; exact own _ _

theorem true_returns_null (ad : AD M) (p : Region M P) (x : SignalD M X)
    (y : SignalD M Y) (s : IsObserved P X Y) (t : ChoiceDef M T) (i : N M) (l : a < b) :
    Vanishes (fun r => P r ∧ T i r ∧ Often (fun j r => ¬Predicts P X Y T i a b j r) r) := by
  let U := fun j r => ¬Predicts P X Y T i a b j r
  let Q := fun r => P r ∧ T i r ∧ Often U r
  have u : ChoiceDef M U := fun j r =>
    (predictsD p x y t (Num.const _) (Num.const _) (Num.const _) j r).neg
  have v : Region M (T i) := fun r => t (Num.const _) r
  have q : Region M Q := fun r => (p r).and ((v r).and (oftenD u r))
  have m : Adapted P X Y U := fun j r z e g h c =>
    not_congr (predicts_adapted P X Y T i a b j r z e g h c)
  have z : Weigh Q (T i) (fun _ => True) b a := by
    apply history_weigh ad p x y s v (fun r => sureD r) u m q
      (fun _ h => ⟨h.1,h.2.2⟩)
    intro w B g k f
    simp only [Weigh,and_true]
    have m := k
    rw [canonical_history] at m
    apply posterior_upper ad p x y t g m
    intro r h
    have c := f r h
    unfold U Predicts at c
    rwa [history_word (k.1 r h).2] at c
  have eq : (fun r => Q r ∧ T i r) = Q :=
    funext fun r => propext ⟨And.left,fun h => ⟨h,h.2.1⟩⟩
  simp only [Weigh,and_true,eq] at z
  exact self_mass_null q z l

end IU222FO.Decode
