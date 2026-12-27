import IU222LayerAddition
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P Q L R : Real M → Prop} {X Y : Real M → Real M}
  {T : N M → Real M → Prop} {i j a b : N M}

def AtDepth (P : Real M → Prop) (X Y : Real M → Real M) (j : N M) (Q : Real M → Prop) :=
  (∀ r, Q r → P r) ∧ ∀ r s, P r → P s → Y r = Y s → Agree (X r) (X s) j → (Q r ↔ Q s)

theorem depth_test (ad : AD M) (x : SignalD M X) (l : Region M L)
    (v : Region M R) (q : Region M Q) (h : AtDepth P X Y j Q)
    (g : ∀ w B, Region M B → MeasuredBy (History P X w) Y B →
      (∀ r, B r → Q r ∧ w = Cyl (X r) j) → Weigh B L R a b) :
    Weigh Q L R a b := by
  let F := fun w r => Q r ∧ w = Cyl (X r) j
  have f : ChoiceDef M F := fun w r => (q r).and (w.eq (cylD (x r) (Num.const _)))
  have u (w) : MeasuredBy (History P X w) Y (F w) := by
    refine ⟨fun r t => ⟨h.1 _ t.1,by rw [t.2]; exact own _ _⟩,?_⟩
    have z (r s) (m : History P X w r) (n : History P X w s) (e : Y r = Y s)
        (y : F w r) : F w s := by
      have k := n.2
      rw [y.2] at k
      have c := agreeCyl k
      exact ⟨(h.2 r s m.1 n.1 e c).mp y.1,y.2.trans (cyl_eq c)⟩
    exact fun r s m n e => ⟨z r s m n e,z s r n m e.symm⟩
  have e : (fun r => ∃ w, F w r) = Q := funext fun _ =>
    propext ⟨fun ⟨_,t,_⟩ => t,fun t => ⟨_,t,rfl⟩⟩
  rw [← e]
  exact weigh_union ad l v f (fun w => g w _ (fun r => f (Num.const _) r) (u w) (fun _ => id))
    (fun _ _ _ v w => v.2.trans w.2.symm)

theorem depth_lower (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) (q : Region M Q) (h : AtDepth P X Y j Q)
    (g : ∀ r, Q r → Predicts P X Y T i a b j r) :
    MassLE Q (fun r => Q r ∧ T i r) a b := by
  have z : Weigh Q (fun _ => True) (T i) a b := by
    apply depth_test ad x (fun r => sureD r) (fun r => t (Num.const _) r) q h
    intro w B l m u
    simp only [Weigh,and_true]
    apply posterior_lower ad p x y t l m
    intro r e
    rw [(u r e).2]; exact g r (u r e).1
  simpa only [Weigh,and_true] using z

theorem depth_upper (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) (q : Region M Q) (h : AtDepth P X Y j Q)
    (g : ∀ r, Q r → ¬Predicts P X Y T i a b j r) :
    MassLE (fun r => Q r ∧ T i r) Q b a := by
  have z : Weigh Q (T i) (fun _ => True) b a := by
    apply depth_test ad x (fun r => t (Num.const _) r) (fun r => sureD r) q h
    intro w B l m u
    simp only [Weigh,and_true]
    apply posterior_upper ad p x y t l m
    intro r e
    rw [(u r e).2]; exact g r (u r e).1
  simpa only [Weigh,and_true] using z

end IU222FO.Decode
