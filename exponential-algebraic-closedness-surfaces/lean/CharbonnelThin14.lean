module
public import CharbonnelLocal14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel
variable {S:Type} {n:ℕ}

/-- The positive limiting class cannot be dense on an open box without interior.
Proof is internal (Baire plus the actual uniform component bounds). -/
theorem Description.thin {B:S→Set (Space n)} (H:Description S B) (s:S)
    (thin:interior (B s)=∅) : interior (closure (B s))=∅ := by
  induction n with
  | zero=>
    have cl:IsClosed (B s):=isClosed_discrete _
    simpa [cl.closure_eq] using thin
  | succ n ih=>
    let e:=unpackH n
    let A:=e.symm ⁻¹' B s
    have hsc:=((H.sigma s).image_of_continuousOn e.continuous.continuousOn)
    rw [e.image_eq_preimage_symm] at hsc
    obtain ⟨C,cp,eq⟩:=hsc
    have th:interior A=∅:=by rw [show A=e.symm ⁻¹' B s from rfl,←e.symm.preimage_interior,thin,preimage_empty]
    have cap (x:Space n):∃K,PieceCover K (fieldSlice A x):=fibre_caps H s x
    have sh (b:RatBand):Quiet (shadowBand A b):=by
      let R:=H.bandView (b.val.1:ℝ) b.val.2
      apply quiet_of_local;intro c r ht
      exact ih (R.ball c r) ht
    have bad:=thin_closure_step (fun i=>(cp i).isClosed) eq.symm cap sh th
    have eq':interior (closure A)=e.symm ⁻¹' interior (closure (B s)):=by
      rw [e.symm.preimage_interior,e.symm.preimage_closure]
    rw [eq'] at bad
    apply eq_empty_iff_forall_notMem.mpr;intro x hx
    have hy:e x∈e.symm ⁻¹' interior (closure (B s)):=by simpa using hx
    rw [bad] at hy;exact hy

theorem Description.quiet {B:S→Set (Space n)} (h:Description S B) (s:S):Quiet (B s) :=
  quiet_of_local fun c r=>(h.ball c r).thin s

/-- A thin positive family lying strictly above height zero has a thin
limiting section at height zero: projection through the limit gains no open
base ball.  This is the full second part of the Charbonnel dimension lemma. -/
theorem Description.zero_thin {B:S→Set (Space (n+1))} (H:Description S B) (s:S)
    (pos:∀w∈B s,0<w 0) (thin:interior (B s)=∅) :
    interior {x:Space n|Fin.cons 0 x ∈ closure (B s)}=∅ := by
  let e:=unpackH n
  let A:=e.symm ⁻¹' B s
  have hsc:=(H.sigma s).image_of_continuousOn e.continuous.continuousOn
  rw [e.image_eq_preimage_symm] at hsc
  obtain ⟨C,cp,eq⟩:=hsc
  have th:interior A=∅:=by rw [show A=e.symm ⁻¹' B s from rfl,←e.symm.preimage_interior,thin,preimage_empty]
  have zcap (x:Space n):∃K,PieceCover K (fieldSlice A x):=fibre_caps H s x
  have positive (z:Space n×ℝ)(hz:z∈A):0<z.2:=pos (e.symm z) hz
  have sr (r:ℝ) (_:0<r):Quiet {x|∃t∈Ioo (0:ℝ) r,(x,t)∈A}:=(H.bandView 0 r).quiet s
  have result:=thin_zero_section (fun i=>(cp i).isClosed) eq.symm zcap positive sr th
  change interior {x:Space n|(x,0)∈e.symm ⁻¹' closure (B s)}=∅
  rwa [e.symm.preimage_closure]
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel
end
