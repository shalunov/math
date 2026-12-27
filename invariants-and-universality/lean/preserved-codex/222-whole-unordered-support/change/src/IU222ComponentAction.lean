import IU222UnitTranslations
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Directions
open IU863.Labels.Walsh (toggleBit toggled toggleD)
set_option maxHeartbeats 8000000
variable {d n i j p q k b : N M} {s t r u v w x C E : Real M} {G : M.obj}
    {R : Real M → Real M → Prop} {F : Real M → N M → N M → Prop}


variable {T : N M → Real M → N M}

def Applies (G : M.obj) (n : N M) (T : N M → Real M → N M) (r s : Real M) :=
  ∀ i, i < n → T i r = T (mate G n r s i) s

theorem applies_back (o : Obstruction x n G C E) (g : Edge x E r s) (v : Applies G n T r s) :
    Applies G n T s r := by
  intro i h
  have t := (v _ (matching o g.rev h).1).symm
  rwa [inverse_match o g.rev h] at t

theorem edit_applies (h : FixedIndex G E n b d T) (z : Safe E r) (v : TailEq r s) :
    Applies G n T r s := by
  obtain ⟨m,w,rfl⟩ := one_change v
  exact fun i l => h.2.1 _ _ z l m w

theorem add_applies (ad : AD M) (o : Obstruction x n G C E) (h : FixedIndex G E n b d T)
    (a : p < d) (u : q < d) : AE M (fun r => Applies G n T r (shear b d p q 0 r)) := by
  apply ((safe_code ad o.small).1.both (column_zero ad b a)).imp
  rintro r ⟨z,j,t⟩
  by_cases e : p = q
  · subst q; exact edit_applies h z (translate_tail a t)
  exact fun i l => h.2.2 _ _ z l p q a u e

theorem appliesD (G : M.obj) (n : N M) (t : Indices M T)
    {r s : Γ → Real M} (a : RV A r) (v : RV A s) :
    D A (fun z => Applies G n T (r z) (s z)) := by
  let i := Num.norm (V.last A)
  exact D.allN ((i.lt (Num.const _)).imp
    ((t i a.up).eq (t (mateD G n a.up v.up i) v.up)))

theorem signed_applies (ad : AD M) (o : Obstruction x n G C E)
    (h : FixedIndex G E n b d T) (a : p < d) (u : q < d) :
    AE M (fun r => Applies G n T r (shear b d p q 0 r) ∧ Applies G n T r (shear b d p q 1 r)) := by
  have l := add_applies ad o h a u
  let A := commandAt b d p q 1
  have g : Region M (fun r => Applies G n T r (shear b d p q 0 r)) :=
    fun v => appliesD G n h.1 v (shear_signal _ _ _ _ _ v)
  apply l.both
  apply ((safe_code ad o.small).1.both (ae_act ad g l A)).imp
  intro r w
  have y := (safe_edge x w.1 A).1
  have v := w.2
  have e : act A = shear b d p q 1 := act_shear a u _ _
  rw [e] at y v
  have c := shear_reverse a u b 1 r
  rw [show bx (1:N M) 1 = 0 by simp [bx,nz]] at c
  rw [c] at v
  exact applies_back o y.rev v

def SignedStable (G : M.obj) (n b d : N M) (T : N M → Real M → N M) (r : Real M) :=
  ∀ p q, p < d → q < d → Applies G n T r (shear b d p q 0 r) ∧
    Applies G n T r (shear b d p q 1 r)

theorem signed_stable (ad : AD M) (o : Obstruction x n G C E)
    (h : FixedIndex G E n b d T) : AE M (SignedStable G n b d T) := by
  let Q := fun a r => lo a < d → hi a < d →
    Applies G n T r (shear b d (lo a) (hi a) 0 r) ∧ Applies G n T r (shear b d (lo a) (hi a) 1 r)
  have v : ChoiceDef M Q := by
    intro Γ A a r i w
    have g (j : N M) := appliesD G n h.1 w (shearD (Num.const b) (Num.const d)
      i.lo i.hi (Num.const j) w)
    exact (i.lo.lt (Num.const _)).imp ((i.hi.lt (Num.const _)).imp ((g 0).and (g 1)))
  have e (a : N M) : AE M (Q a) := by
    by_cases t : lo a < d ∧ hi a < d
    · exact (signed_applies ad o h t.1 t.2).imp (fun _ g _ _ => g)
    exact ae_all fun _ e f => (t ⟨e,f⟩).elim
  apply (codes_ae ad v e).imp
  intro r w p q
  simpa only [Q,lo_cp,hi_cp] using w (cp p q)

end Directions
end IU222FO.Decode
