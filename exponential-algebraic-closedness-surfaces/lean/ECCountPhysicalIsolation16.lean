module
public import ECCountPhaseGauge16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module Matrix
namespace EAC.ResultI.StrictCone.OrdLift16
open EAC.ResultI.Count HP Return14 Toric16 Toric16.FiniteAtlas Toric16.General16 Normal14
open Phase15 Freeze15 Freeze15.Hol Freeze15.Rows FlatSlice16
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}
variable {L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}{F:ResidualFrame L B}{b:WeightCone 2}
variable {C:CoordinatesAt F b}{Γ:Set (WeightCone (n-B.h))}
namespace OrdinaryPath
variable {T:OrdinaryPath C Γ}{a:ℕ}{base:Set (Vec a)}{τ:Vec 3→CoordRing base→ₐ[ℂ]ℂ}
variable {J:Type}[Fintype J]{D:Option J→LiveBank base (n-B.h) τ (center C.v)}

theorem Landing.isolated_physical (A:T.Landing D)(generic:∀q:Row n,wt q (L.leading b)=0↔L.identical q)(an:AnalyticAt ℂ L.S (center b))
    (inj:∀i,Function.Injective (D i).data.w)(Y:Option J→Set (Vec (a+(n-B.h))))
    (val:∀i,∀ω:CoordRing base→ₐ[ℂ]ℂ,ω (D i).h≠0→(D i).data.valid (Y i) ω)
    (main:(D none).data.d≤finrank ℝ C.read.ker)(exc:∀i:J,(D (some i)).data.d<finrank ℝ C.read.ker)
    (same:Γ=valuedSupport (D none).data.w (T.freeze (D none)).residue (fun i=>((D none).order i:ℝ))):
    ∃R:ℕ→ℝ,Tendsto R atTop atTop ∧∃θ:Tor (n-B.h),
      Tendsto (fun m=>angle (fun i=>(T.physicalAt (R m) i).im)) atTop (𝓝 θ) ∧
      ∃z₀:Vec 2,(∀ᶠz in 𝓝 (0:Vec 2),Fin.cons 1 (wave (C:=C) θ (z₀+z))∈HSupport (D none).data.w (T.freeze (D none)).s ↔z=0) ∧
        ∀j:J,Fin.cons 1 (wave (C:=C) θ z₀)∉HSupport (D (some j)).data.w (T.freeze (D (some j))).s:=by
  let mainB:=T.freeze (D none)
  let E (j:J):=toricSupport (D (some j)).data.w (T.freeze (D (some j))).s
  let W':=toricSupport (D none).data.w mainB.s
  have hi:¬AtLeast W' Prod.snd (finrank ℝ C.read.ker+1):=fun bad=>
    mainB.record_upper (inj _) (Y _) (val _) T.near T.clock (bad.down (by change (D none).data.d+1≤_;omega))
  have lo (j:J):¬AtLeast (E j) Prod.snd (finrank ℝ C.read.ker):=fun bad=>
    (T.freeze (D (some j))).record_upper (inj _) (Y _) (val _) T.near T.clock (bad.down (by have :=exc j;change (D (some j)).data.d+1≤_;omega))
  have fan:=mainB.retained_fan (inj _) (Y _) (val _) T.near T.clock A.P (same ▸ A.sub) A.w A.mem A.δ (A.records none)
  have patch:A.U⊆T.normMap '' Trop W':=A.patch.trans (image_mono (fun z hz=>fan.2 z hz.1 hz.2))
  obtain ⟨S⟩:=exhausted_section (W:=W') (toric_support_closed ..) (fun _ h=>h.1) hi E (fun _=>toric_support_closed ..) lo T.normMap A.U A.op A.ne patch 0
  let q:=S.g 0
  obtain ⟨R,rt,θ,ph,fix⟩:=A.recurrent (angle (imagVec q))
  have wtst (i:Option J) (z:Vec 2):=T.wave_test generic an (D i) q S.modulus θ (fix i) z
  have ⟨ig,ker⟩:=T.compl_plane an
  refine ⟨R,rt,θ,ph,baseHit (C:=C) q,(S.isolates _ ig ker).mono (fun z hz=>(wtst none z).trans hz),fun j h=>?_⟩
  have vis:=(wtst (some j) 0).mp (by simpa only [add_zero] using h)
  apply S.patch.self_of_nhds.2.1 j
  simpa only [map_zero,add_zero] using vis

end OrdinaryPath
end EAC.ResultI.StrictCone.OrdLift16
end

