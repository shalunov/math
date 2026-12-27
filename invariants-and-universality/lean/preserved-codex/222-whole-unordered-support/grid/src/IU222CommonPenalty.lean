import IU222FullPenalty
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Stopping
set_option maxHeartbeats 6500000
variable {P Q U : Real M → Prop} {X Y : Real M → Real M} {J F H : Real M → N M}
    {T : N M → Real M → Prop} {B R : N M → Real M → N M}
    {a b c d i j k m n o l q z : N M} {r s : Real M}


open Directions
variable {G : M.obj} {x C E u v : Real M} {f g : Fn M}
    {J₀ L T₀ U₀ V₀ : N M → Real M → N M} {W : Stream M} {h : N M}

def Ceiling (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (J : N M → Real M → N M) (o d : N M) (L : N M → Real M → N M) (s r : Real M) (q : N M) :=
  ∀ i, i < n → ∀ a, Level d a → ∀ m z, m < z →
    due k f G E n J o d L s a z m (install (f i) r) ≤ weighted q (cubeScale z)

theorem ceiling_mono (e : Ceiling k f G E n J₀ o d L s r q) (v : q ≤ h) :
    Ceiling k f G E n J₀ o d L s r h :=
  fun i u a l m z w => ll (e i u a l m z w) (wt_monoL _ v)

theorem common_penalty (y : Chart k f) (t : Indices M J₀) (p : Chart d g)
    (e : Indices M L) (v : Paid k f G E n J₀ o d L s r) :
    ∃ q, Ceiling k f G E n J₀ o d L s r q := by
  let F := due k f G E n J₀ o d L s
  have u : Bundle M F := bundle_due (domainD y n E) (residualD k) (pickedD y G t)
    o d (guideD y G E n t o d e s)
  let A := fun b q => lo b < n → hi b < pow d → ∀ m z, m < z →
    F (g (hi b)) z m (install (f (lo b)) r) ≤ weighted q (cubeScale z)
  have j : SeqDef M A := by
    intro Γ C b q l h
    let m := (Num.norm (V.last C)).up
    let z := Num.norm (V.last C.up)
    have x := installD ((FnV.fixed y.1).call l.lo) (RV.const r)
    have g₀ := (FnV.fixed p.1).call l.hi
    exact (l.lo.lt (Num.const _)).imp ((l.hi.lt (Num.const _)).imp
      (D.allN (D.allN ((m.lt z).imp ((u g₀.up.up z m x.up.up).le
        (weightedD h.up.up (weightedD z (weightedD z z))))))))
  have a : ∀ b q q', q ≤ q' → A b q → A b q' :=
    fun _ _ _ l v x y m z g => ll (v x y m z g) (wt_monoL _ l)
  have w : ∀ b, b < cp n (pow d) → ∃ q, A b q := by
    intro b _
    by_cases c : lo b < n ∧ hi b < pow d
    · obtain ⟨q,l⟩ := v.2 _ c.1 _ (p.2.has c.2)
      exact ⟨q,fun _ _ => l⟩
    exact ⟨0,fun i j => (c ⟨i,j⟩).elim⟩
  obtain ⟨q,h⟩ := finite_ceiling j a (cp n (pow d)) w
  refine ⟨q,fun i l j c => ?_⟩
  obtain ⟨b,u,rfl⟩ := (p.2.2 j).mp c
  have z := h (cp i b) (cp_lt (llt (monoL _ (.inr l)) (strictR _ u)))
  simp only [A,lo_cp,hi_cp] at z
  exact z l u

end Stopping
end IU222FO.Decode
