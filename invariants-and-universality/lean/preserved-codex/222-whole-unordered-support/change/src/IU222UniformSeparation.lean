import IU222DiffuseComponent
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


variable {T L : N M → Real M → N M} {f g : Fn M} {a z : N M} {W : Stream M}

def Wide (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d : N M) (L : N M → Real M → N M) (a : N M)
    (g : Fn M) (s r : Real M) :=
  ∀ c, ∃ m, ∀ l, m ≤ l → ∀ z, m ≤ z →
    ∀ i j p q, i < n → j < n → p < pow d → q < pow d → L i r = a →
      Nonzero d (unword (g p)) → weighted c (square z) <
        Dist (traceAt k f G E n T b d r i (unword (g p)))
          (traceAt k f G E n T b d s j (unword (g q))) z l

theorem wide (h : Chart k f) (t : Indices M T) (e : Indices M L) (y : Chart d g)
    (w : ∀ j w, Escapes k f G E n T b d L a s j w r) :
    Wide k f G E n T b d L a g s r := by
  intro c
  let Q := fun (u m : N M) =>
    lo u < n → L (lo u) r = a → Nonzero d (unword (g (lo (hi (hi u))))) →
    ∀ l, m ≤ l → ∀ z, m ≤ z → weighted c (square z) <
      Dist (traceAt k f G E n T b d r (lo u) (unword (g (lo (hi (hi u))))))
        (traceAt k f G E n T b d s (lo (hi u)) (unword (g (hi (hi (hi u)))))) z l
  have v : SeqDef M Q := by
    intro Γ A u m z v
    let i := z.lo
    let j := z.hi.lo
    let p := unwordD ((FnV.fixed y.1).call z.hi.hi.lo)
    let q := unwordD ((FnV.fixed y.1).call z.hi.hi.hi)
    let l := Num.norm (V.last A)
    let a₀ := Num.norm (V.last A.up)
    apply D.imp (i.lt (Num.const _))
    apply D.imp ((e i (RV.const _)).eq (Num.const _))
    apply D.imp (directionD d p)
    apply D.allN; apply D.imp (v.up.le l)
    apply D.allN; apply D.imp (v.up.up.le a₀)
    exact (weightedD (Num.const _) (weightedD a₀ a₀)).lt (pairCostD h G E n t b d
      (RV.const _) i.up.up p.up.up (RV.const _) j.up.up q.up.up a₀ l.up)
  have up : ∀ i m m', m ≤ m' → Q i m → Q i m' :=
    fun _ _ _ z u x l v j e a p => u x l v j (ll z e) a (ll z p)
  let B := cp n (cp n (cp (pow d) (pow d)))
  have q (u : N M) (_ : u < B) : ∃ m, Q u m := by
    by_cases p : lo u < n ∧ L (lo u) r = a ∧ Nonzero d (unword (g (lo (hi (hi u)))))
    · have A := w (lo (hi u)) (unword (g (hi (hi (hi u))))) _ p.1 p.2.1 _ p.2.2
      obtain ⟨m,l⟩ := separate (stable_trace h G E n t b d _ _ _)
        (stable_trace h G E n t b d _ _ _) A c
      exact ⟨m,fun _ _ _ => l⟩
    exact ⟨0,fun g i j => (p ⟨g,i,j⟩).elim⟩
  obtain ⟨m,l⟩ := finite_ceiling v up B q
  refine ⟨m,fun j y z x i t p q h₁ h₂ h₃ h₄ e d₀ => ?_⟩
  have V := l (cp i (cp t (cp p q))) (cp_lt (llt (monoL _ (.inr h₁))
    (strictR _ (cp_lt (llt (monoL _ (.inr h₂)) (strictR _ (cp_lt
      (llt (monoL _ (.inr h₃)) (strictR _ h₄)))))))))
  simp only [Q,lo_cp,hi_cp] at V
  exact V h₁ e d₀ j y z x

end Directions
end IU222FO.Decode
