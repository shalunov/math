import IU222PosteriorLearns
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P Q R I L U : Real M → Prop} {Y W : Real M → Real M}
    {a b c d : N M}

theorem mass_chain (p : Region M P) (r : Region M R)
    (u : MassLE P Q a b) (v : MassLE Q R c d) :
    MassLE P R (weighted a c) (weighted b d) := by
  apply massLE_of_error p r (plus (weighted b d) (weighted c b))
  intro k
  have z := wt_monoR c (massLE_def.mp u k)
  have e := wt_monoR b (massLE_def.mp v k)
  rw [weighted_s b,wt_add c,← wt_assoc c a,wt_comm c a,← wt_assoc c b,wt_comm c b] at z
  rw [← wt_assoc b c,← wt_assoc b d,weighted_s] at e
  rw [wt_comm c b,← add_assoc]
  exact ll z (monoL _ e)

theorem real_eq_d {r s : Γ → Real M} (u : RV A r) (v : RV A s) :
    D A (fun g => r g = s g) :=
  (u.v.eq v.v).congr (fun _ => ⟨Real.ext,congrArg Real.v⟩)

/-- On the selected child I, conditioning on the next history with W
gives exactly the old observation cells restricted to I. -/
def Refinement (P Q I : Real M → Prop) (Y W : Real M → Real M) :=
  (∀ r, P r → I r → Q r) ∧
  (∀ r s, P r → I r → Q s → W r = W s → P s ∧ I s ∧ Y r = Y s) ∧
  (∀ r s, P r → I r → P s → I s → Y r = Y s → W r = W s)

def Restriction (P I : Real M → Prop) (Y : Real M → Real M)
    (L U : Real M → Prop) (r : Real M) :=
  P r ∧ L r ∧ ∀ s, P s → I s → Y r = Y s → U s

theorem restrictedD (p : Region M P) (i : Region M I) (y : SignalD M Y)
    (l : Region M L) (u : Region M U) : Region M (Restriction P I Y L U) := by
  intro Γ A r a
  let s := RV.view (V.last A)
  exact (p a).and ((l a).and (allR ((p s).imp ((i s).imp
    ((real_eq_d (y a.up) (y s)).imp (u s))))))

def ReadsOn (P : Real M → Prop) (Y : Real M → Real M) (L : Real M → Prop) :=
  ∀ r s, P r → P s → Y r = Y s → (L r ↔ L s)

theorem restricted_left (l : ReadsOn P Y L) (I U : Real M → Prop) :
    MeasuredBy P Y (Restriction P I Y L U) := by
  refine ⟨fun _ => And.left,fun r s u v e =>
    and_congr (iff_of_true u v) (and_congr (l r s u v e) ?_)⟩
  rw [e]

theorem restricted_right (f : Refinement P Q I Y W) (l : ReadsOn P Y L)
    (U : Real M → Prop) :
    MeasuredBy Q W (fun r => Restriction P I Y L U r ∧ I r) := by
  have g (r s : Real M) (z : Q s) (e : W r = W s)
      (v : Restriction P I Y L U r ∧ I r) : Restriction P I Y L U s ∧ I s := by
    obtain ⟨t,u,d⟩ := f.2.1 r s v.1.1 v.2 z e
    exact ⟨((restricted_left l I U).2 r s v.1.1 t d).mp v.1,u⟩
  exact ⟨fun r h => f.1 r h.1.1 h.2,fun r s u v e => ⟨g r s v e,g s r u e.symm⟩⟩

theorem restricted_in (f : Refinement P Q I Y W) (u : ReadsOn Q W U)
    {r : Real M} (h : P r) (g : I r) (l : L r) (v : U r) :
    Restriction P I Y L U r :=
  ⟨h,l,fun s p i e => (u r s (f.1 _ h g) (f.1 _ p i) (f.2.2 _ _ h g p i e)).mp v⟩

end IU222FO.Decode
