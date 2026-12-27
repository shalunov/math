import IU222PosteriorLimit
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P Q : Real M → Prop} {X Y : Real M → Real M} {T : N M → Real M → Prop}
  {a b i w : N M}

/-- Calibration on any coded observation test contained in the lower
cut, for the law already localized to a prescribed input history. -/
theorem posterior_lower (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) (q : Region M Q) (h : MeasuredBy (History P X w) Y Q)
    (u : ∀ r, Q r → EventuallyAbove P X Y T i w a b (Y r)) :
    MassLE Q (fun r => Q r ∧ T i r) a b := by
  have g : Region M (T i) := fun r => t (Num.const _) r
  have e : ∀ r, Q r → Returns (History P X w) (fun _ => True) (T i) Y a b r := by
    intro r v
    apply recurrent_lower p x y g
    obtain ⟨c,d,m,l,z⟩ := u r v
    have j := above_den (u r v)
    intro k
    refine ⟨plus k m,leP _ _,?_⟩
    obtain ⟨f,t⟩ := z (plus k m) (by rw [IU823FO.comm]; exact leP _ _)
    rw [wt_comm b c] at l
    exact ⟨f,cross_less (.inr l) j t⟩
  have v := returns_weigh (L:=fun _ => True) ad
    (fun r => histD p x (Num.const w) r) (fun r => sureD r) g y q h e
  simpa only [Weigh,and_true] using v

theorem posterior_upper (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) (q : Region M Q) (h : MeasuredBy (History P X w) Y Q)
    (u : ∀ r, Q r → ¬EventuallyAbove P X Y T i w a b (Y r)) :
    MassLE (fun r => Q r ∧ T i r) Q b a := by
  rintro ⟨k,z⟩
  obtain ⟨l,v⟩ := between_ratios z
  let c := plus a (units (fun r => Q r ∧ T i r) k)
  let d := plus b (S (units Q k))
  have g : Region M (T i) := fun r => t (Num.const _) r
  have e : ∀ r, Q r → Returns (History P X w) (T i) (fun _ => True) Y d c r := by
    intro r f
    apply recurrent_upper
    rintro ⟨m,z⟩
    exact u r f ⟨c,d,m,l,z⟩
  have m := returns_weigh (R:=fun _ => True) ad
    (fun r => histD p x (Num.const w) r) g (fun r => sureD r) y q h e
  simp only [Weigh,and_true] at m
  exact nlt (massLE_def.mp m k) v

end IU222FO.Decode
