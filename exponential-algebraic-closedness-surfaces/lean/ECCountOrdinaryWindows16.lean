module
public import ECCountGuardedWindow16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Return14 Normal14 Freeze15 Freeze15.Hol Freeze15.Rows Phase15 FlatSlice16
variable {n:ℕ}{V W:Set (Point n)}{R:Point n→Prop}
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ordinary path and its physical fibre can be chosen before prescribing the
polynomial open. The marked Chow family then carries the prescribed exclusion
through the phase return. -/
theorem ordinary_windows_for_principal_opens (surf : Surface V) (st : Strict V)
    (req : Request V R) :
    ∃ W, FiberModel V R W ∧ ∀ {S : Point n → Prop} {f}, Principal V S f →
      ∀ X, InitialComponent V X → FiberTest W X → Nonempty (Window V S) := by
  classical
  obtain ⟨P,pLive,pGuard⟩:=additive_good surf
  obtain ⟨W,M,all⟩:=ordinary_guarded_path surf st (selector_ranks surf st) req
  refine ⟨W,M,?_⟩
  intro S f prin X ic ft
  obtain ⟨L,B,bi,base,F,D,Z,z,cz,iz,sub,fix,cy,iy,im,rk,σ,ng,cover,τ,slot,K,j,bd,ready⟩:=all X ic ft
  obtain ⟨A⟩:=marked_family F D surf.1.1 surf.1.2.1 prin.1 prin.2.1
  obtain ⟨pguard,pgLive,pgRead⟩:=additive_guard_slot B.L base P pLive
  letI:(coordIdeal (actualBase V B.L)).IsPrime:=coordPrime _ (mixed_prime surf.1.1 surf.1.2.1 B.L)
  obtain ⟨o,u,fr⟩:=ready (fun l:pullSlots A.E=>(A.E l.1).A l.2) (fun l:pullSlots A.E=>(A.E l.1).Q l.2)
    (fun l=>by rw [A.ones];exact one_ne_zero) (A.h₀*pguard) (mul_ne_zero A.nz pgLive)
  have stable:=(centers_cont (d:=2)).continuousAt.tendsto (x:=L.v) |>.eventually (L.hol.eventually_analyticAt.and slot.eventually_nhds)
  obtain ⟨b,⟨C,T,repr,⟨path⟩,gen,poles,reg,read,imag,zero,ker,⟨e,eq⟩⟩,an,ss⟩:=(fr.and_eventually stable).exists
  have g:C.G (center C.v)=center b:=C.atv
  have near:=C.analyticG.continuousAt.tendsto.eventually (g ▸ ss)
  have slot':∀ᶠs in 𝓝 (center C.v),s 0≠0→baseSlot _ (τ (C.G s))=Fin.append (L.physical (C.G s)) (hVal (B:=B) (L.physical (C.G s))):=by
    filter_upwards [near,C.right] with s hs hr nz;exact hs (hr.2 ▸ nz)
  have bound:=component_upper_at_ordinary surf M L B F D
  have de:=e.finrank_eq
  exact original_guarded_window prin surf.1.1 surf.1.2.1 D A σ ng τ P pGuard pguard pgRead slot' o u repr path an gen j poles (by omega)
/-- The request-specific form used by the existence proof. -/
theorem actual_ordinary_windows (surf : Surface V) (st : Strict V) (req : Request V R)
    {f : (Coord n → ℂ) → ℂ} (prin : Principal V R f) :
    ∃ W, FiberModel V R W ∧ ∀ X, InitialComponent V X → FiberTest W X →
      Nonempty (Window V R) := by
  obtain ⟨W, M, windows⟩ := ordinary_windows_for_principal_opens surf st req
  exact ⟨W, M, windows prin⟩

end EAC.ResultI.StrictCone.OrdLift16
end

