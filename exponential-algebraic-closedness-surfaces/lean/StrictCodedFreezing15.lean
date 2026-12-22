module
public import StrictPhysicalCode15
@[expose] public section
noncomputable section
open Set Filter Topology Metric Matrix
namespace EAC.ResultI.Phase15
open StrictCone StrictCone.Freeze15 StrictCone.Freeze15.Rows Return14
variable {n:ℕ} {V:Set (Point n)}
def CodedPhysical (w:WeightedContact V) (b:Fin 2→ℝ):Prop:=
  CodedPuncturedAt (fun z=>w.s (unpack z)) (center b) ∧ CodedPuncturedAt (jointPhysical w) (center b)
theorem physical_open {w:WeightedContact V} {b:Fin 2→ℝ} (h:CodedPhysical w b):
    ∀ᶠ a in 𝓝 b,CodedPhysical w a:=
  centers_cont.continuousAt.tendsto.eventually ((code_open h.1).and (code_open h.2))
/-- The actual Nash sheet and BOTH orders of freezing occur at the same imaginary center.
O2 is a countable avoidance test, not an open condition; the graph-code and O1 conditions
are open and are intersected BEFORE applying O2. -/
theorem coded_freezing (surf:Surface V) (w:WeightedContact V) (onB:w.onBase) (v:Fin 2→ℝ) (box:v∈w.box):
    ∃D:FullBlock (jointPhysical w) (center v),Indep D.L ∧
      ∃τ:Vec 3→CoordRing (productBase (addClosure V) D.h)→ₐ[ℂ]ℂ,
      (∀ᶠ z in 𝓝 (center v),z 0≠0→baseSlot _ (τ z)=physicalSlot w D.L z) ∧
      ∃K:ℕ,∃j:{q:Row n//q∈outside D}→ℕ,(∀q,j q+1≤K) ∧
      ∀{J:Type} [Fintype J] (A Q:J→CoordRing (productBase (addClosure V) D.h)),(∀i,Q i≠0)→
        ∀c:CoordRing (productBase (addClosure V) D.h),c≠0→
          ∃k:J→ℤ,∃u:J→Vec 3→ℂ,∃ᶠ b in 𝓝 v,CodedPhysical w b ∧ CoefficientsOn τ A Q c (center b) k u ∧
            ∀q:{q:Row n//q∈outside D},∃h,OrderUnit (fun z=>lin q.val (jointPhysical w z)) (center b) (-((j q+1:ℕ):ℤ)) h:=by
  obtain ⟨D,ind,τ,phys,allq⟩:=weighted_enlarged_freeze surf w onB v box
  have non (q:Row n) (hq:q∈outside D):¬Removable (fun z=>lin q (jointPhysical w z)) (center v):=by
    rintro ⟨h,ha,e⟩
    have good:RegularRow (jointPhysical w) (center v) q:=⟨h,ha,e.mono (fun z hz nz=>(hz nz).symm)⟩
    obtain ⟨i,io,ni⟩:=hq
    exact ni ((D.complete q).mp good i io)
  obtain ⟨K,j,small,freq⟩:=common_O2_near v (jointPhysical w) (joint_poles w v (w.inside v box)) _ non
  refine ⟨D,ind,τ,phys,K,j,small,?_⟩
  intro J _ A Q nq c nc
  obtain ⟨k,u,openq⟩:=allq A Q nq c nc
  let O:=fun b=>CoefficientsOn τ A Q c (center b) k u
  have fo:∃ᶠ b in 𝓝 v,∀ᶠ a in 𝓝 b,O a:=
    openq.mono fun b hb=>centers_cont.continuousAt.tendsto.eventually hb
  have fr:∀ᶠ c in 𝓝 v,∃ᶠ b in 𝓝 c,CodedPhysical w b:=physical_code_near surf w onB v (w.inside v box)
  have together:=inter_near (fo.mono fun b hb=>hb.eventually_nhds) fr
  have merged:=inter_near (together.mono fun b h=>(physical_open h.2).and h.1) freq
  exact ⟨k,u,merged.mono fun b h=>⟨h.1.1,h.1.2,h.2⟩⟩
end EAC.ResultI.Phase15
end
