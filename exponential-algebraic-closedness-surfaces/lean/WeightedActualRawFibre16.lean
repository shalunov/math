module
public import WeightedRawFibreCode16
@[expose] public section
noncomputable section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Classical
namespace EACJensen16
variable {c:ℂ} {f:ℂ→ℂ} {r R:ℝ}

open EAC EAC.ResultI EAC.ResultI.Count EAC.ResultI.Count.HP EAC.ResultI.Count.HP.Local EAC.ResultI.Phase15 EAC.ResultI.StrictCone EAC.ResultI.StrictCone.Freeze15
open EAC.ResultI.Weighted15.Wronskian16
namespace Raw16
variable {p m n b k N:ℕ}
def physical (f:Vec m→Vec n)(H:Fin b→Fin n→ℤ)(c a:Fin b→Fin p)
    (P:Fin k→MvPolynomial (Vars p m n b) ℂ)(q:Vec p)(v:Vec m):Prop:=
  ∀j,MvPolynomial.eval (env q v (f v) (fun i=>q (a i)*Complex.exp (shift H c q (f v) i))) (P j)=0
theorem on_box {A:Set (Vec m×Vec n)}(f:Vec m→Vec n)(v:Vec m)(chart:∀h,(v,h)∈A ↔ h=f v)
    (np:0<N)(H:Fin b→Fin n→ℤ)(c a:Fin b→Fin p)(P:Fin k→MvPolynomial (Vars p m n b) ℂ)(q:Vec p)
    (cap:∀i,-Real.pi<(shift H c q (f v) i/N).im ∧ (shift H c q (f v) i/N).im≤Real.pi):
    raw A N H c a P (encode q) (encode v) ↔ physical f H c a P q v:=by
  simp only [raw,decoded,physical]
  constructor
  · rintro ⟨h,y,hit,slots,polys⟩
    obtain rfl: h=f v:=(chart h).mp hit
    have yy:y=fun i=>q (a i)*Complex.exp (shift H c q (f v) i):=funext fun i=>
      (expSlot_iff np _ _ _ (cap i).1 (cap i).2).mp (slots i)
    simpa [yy] using polys
  · intro polys
    exact ⟨_,_,(chart _).mpr rfl,fun i=>(expSlot_iff np _ _ _ (cap i).1 (cap i).2).mpr rfl,polys⟩

theorem weighted_raw_code {V:Set (Point n)}(sf:Surface V)(w:WeightedContact V)(base:w.onBase)
    (v:Fin 2→ℝ)(inside:imagCenter v∈w.O)(np:0<N)(H:Fin b→Fin n→ℤ)(c a:Fin b→Fin p)
    (P:Fin k→MvPolynomial (Vars p 3 n b) ℂ):
    ∀ᶠu in 𝓝 v,∃ᶠs in 𝓝 u,∃R:CR p→CR 3→Prop,codedFibres R ∧
      ∀ᶠ z in 𝓝 (center s),z 0≠0→∀q:Vec p,
        (∀i,-Real.pi<(shift H c q (jointPhysical w z) i/N).im ∧ (shift H c q (jointPhysical w z) i/N).im≤Real.pi)→
        (R (encode q) (encode z) ↔ physical (jointPhysical w) H c a P q z):=by
  filter_upwards [physical_code_near sf w base v inside] with u hu
  apply hu.mono;intro s hs
  obtain ⟨A,ac,chart⟩:=hs.2
  exact ⟨raw A N H c a P,raw_coded A ac N H c a P,chart.mono fun z hz zn q cap=>on_box _ _ (hz zn) np H c a P q cap⟩
end Raw16
end EACJensen16
end
