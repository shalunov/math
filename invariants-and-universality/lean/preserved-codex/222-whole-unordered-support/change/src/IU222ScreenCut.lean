import IU222DurableRoots
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {x W r : Real M} {l h n k : N M} {c : M.obj}

def FullShadow (W : Real M) (k l n : N M) (r : Real M) :=
  ∀ s, Agree r s n → Crowded l (stage W k n) s

theorem shadowD (W : Real M) (k l : N M) : ChoiceDef M (FullShadow W k l) := by
  intro Γ A i r u v
  apply allR
  let s := RV.view (V.last A)
  apply D.imp (agreeD v.up s u.up)
  exact crowdD (P:=fun t => stage W k (i t.1)) l s
    (stageD (RV.const _) (Num.const _) u.up.up (shiftsD (Num.norm (V.last _)) s.up))

theorem shadow_local (W : Real M) (k l n : N M) : Local n (FullShadow W k l n) :=
  fun _ _ e a s u => a s (fun i m => (e i m).trans (u i m))

theorem shadow_mono (W : Real M) (k l i j : N M) (e : i ≤ j) (r : Real M)
    (v : FullShadow W k l i r) : FullShadow W k l j r :=
  fun s h => crowd_up (stageR _ _ _) (stageR _ _ _) (stage_mono e) (v s (h.mono e))

theorem shift_modulus (l n : N M) :
    ∃ m, ∀ a, a < twice l → ∀ r s, Agree r s m → Agree (shifts a r) (shifts a s) n := by
  let H := fun a m => ∀ i, i < n → columnStep (gen a) i < m
  have d : SeqDef M H := by
    intro Γ A a m u v
    let j := Num.norm (V.last A)
    let b := (FnV.fixed (rowUp_comp (fun _ => 0)).1).call j.lo
    exact D.allN ((j.lt (Num.const n)).imp ((b.cp (genD u.up j.hi)).lt v.up))
  have z (a : N M) (_ : a < twice l) : ∃ m, H a m := by
    obtain ⟨m,b⟩ := finite_bound (step_comp (gen_comp (tag 0) a)).1 n
    exact ⟨S m,fun i v => ltS.mpr (b i v)⟩
  obtain ⟨m,f⟩ := finite_ceiling d (fun _ _ _ e p i v => tll (p i v) e) _ z
  refine ⟨m,fun a g r s w i v => ?_⟩
  rw [shifts,reindex_bit (step_comp (gen_comp r a)).1,reindex_bit (step_comp (gen_comp r a)).1]
  exact w _ (f a g i v)

theorem shadow_cover (e : Crowded l (OpenAt W k) r) : ∃ n, FullShadow W k l n r := by
  let Q := fun a n => OpenAt W k (shifts a r) → stage W k n (shifts a r)
  have d : SeqDef M Q := fun a n =>
    (openR _ _ (shiftsD a (RV.const _))).imp
      (stageD (RV.const _) (Num.const _) n (shiftsD a (RV.const _)))
  have z (a : N M) (_ : a < twice l) : ∃ n, Q a n := by
    by_cases h : OpenAt W k (shifts a r)
    · obtain ⟨n,y⟩ := (covered _ _ _).mp h
      exact ⟨n,fun _ => y⟩
    exact ⟨0,fun t => (h t).elim⟩
  obtain ⟨n,p⟩ := finite_ceiling d (fun _ _ _ e g u => stage_mono e _ (g u)) _ z
  obtain ⟨m,v⟩ := shift_modulus l n
  refine ⟨plus n m,fun s a => ?_⟩
  apply ll e
  apply (hits_card l (P:=OpenAt W k) (fun t => openR _ _ t) r).subset
    (hits_card l (stageR _ _ _) s)
  exact fun i b => ⟨b.1,stage_mono (leP _ _) _
    (stageL W k n _ _ (v i b.1 r s (a.mono (leQ _ _))) (p i b.1 b.2))⟩

end IU222FO.Decode
