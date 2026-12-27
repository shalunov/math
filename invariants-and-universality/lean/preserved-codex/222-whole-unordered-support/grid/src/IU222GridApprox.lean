import IU222GridWidth
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Switch
set_option maxHeartbeats 8000000
variable {T L : N M → Real M → N M} {f g : Fn M} {k n b d i j p q a : N M}
    {G : M.obj} {x C E r s u v w : Real M} {P Q : Real M → Prop}
    {Y F : Real M → Real M}


open IU863.Labels.Walsh Lean.Grind.OrderedRing
set_option maxHeartbeats 12000000
variable {m c h : N M} {A₀ B₀ : Real M → Z M}


open Directions
variable {B D : N M → Real M → Z M} {H R : Z M} {z : N M}
local notation "Σₜ" => IU863.Labels.Walsh.total


variable {B₀₀ : Real M → Real M → Z M} {l : N M}


theorem selector (ad : AD M) (e : Region M P) (l : N M) :
    ∃ F : Real M → Real M, SignalD M F ∧
      (∀ r s, Agree r s l → F r = F s) ∧ ∀ r, P r → P (F r) ∧ Agree r (F r) l := by
  let J := fun i r => P r ∧ Cyl r l = i
  let U := fun i r => (∃ s, J i s) → J i r
  have u : ChoiceDef M U := by
    intro Γ A i r a b
    let s := RV.view (V.last A)
    exact (D.exR ((e s).and ((cylD s (Num.const _)).eq a.up))).imp
      ((e b).and ((cylD b (Num.const _)).eq a))
  obtain ⟨H,h⟩ := real_choice ad u (fun i => by
    by_cases t : ∃ s, J i s
    · exact ⟨_,fun _ => t.choose_spec⟩
    exact ⟨tag 0,fun a => (t a).elim⟩)
  refine ⟨fun r => IU821FO.entry M H (Cyl r l),
    fun r => entryD (V.const _) (cylD r (Num.const _)),?_,?_⟩
  · intro r s a; dsimp only; rw [cyl_eq a]
  intro r p
  have q := h (Cyl r l) ⟨r,p,rfl⟩
  exact ⟨q.1,agrees q.2.symm⟩

theorem finite_approx (ad : AD M) {J : N M → Real M → Prop} (t : ChoiceDef M J)
    (n k : N M) :
    ∃ (l : N M) (F : Real M → Real M), SignalD M F ∧
      (∀ r s, Agree r s l → F r = F s) ∧
      Thin (fun r => ¬∀ i, i < n → (J i r ↔ J i (F r))) k := by
  obtain ⟨a,l,f,h⟩ := chart_exists n
  let U := fun w => J (Decode.label a f (install w (tag 0)))
  have u : ChoiceDef M U := fun w r => t (Decode.labelD h (installD w (RV.const _))) r
  obtain ⟨G,m,p⟩ := word_tests ad u a k
  have e : Region M (fun r => ¬Mistake U G a m r) := fun r => (mistakeD u G a m r).neg
  obtain ⟨F,v,y,q⟩ := selector (P:=fun r => ¬Mistake U G a m r) ad e m
  refine ⟨m,F,v,y,p.sub ?_⟩
  intro r b
  apply byContradiction
  intro j
  apply b
  intro i g
  have z := tll g l
  have w := h.2.has z
  obtain ⟨d,x⟩ := q r j
  have r₁ : U (f i) r ↔ stage (IU821FO.entry M G (f i)) 0 m r :=
    byContradiction fun t => j ⟨_,w,t⟩
  have r₂ : U (f i) (F r) ↔ stage (IU821FO.entry M G (f i)) 0 m (F r) :=
    byContradiction fun t => d ⟨_,w,t⟩
  have Y := stageL (IU821FO.entry M G (f i)) 0 m
  have eq := r₁.trans ((Iff.intro (Y _ _ x) (Y _ _ (fun i e => (x i e).symm))).trans r₂.symm)
  simpa only [U,(chart_install h z (tag 0)).1] using eq

end Switch
end IU222FO.Decode
