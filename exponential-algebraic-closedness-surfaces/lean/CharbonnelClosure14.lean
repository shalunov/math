module
public import CharbonnelSigns14
public import PfaffCylinders14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel
open EAC.ResultI.Count.HP.Uniform Uniform.SurfaceSigns Uniform.SurfaceCount Uniform.Generic14
variable {d k:ℕ} {I S:Type}
def signValues (P:Fin k→ParamPoly I d) (q:I→ℝ) (z:Space d) : Fin k→ℝ:=fun i=>readPoly (P i) q z
def tubeTest (s:Fin k→Fin 3) (P:Fin k→ParamPoly I d) (v:(I⊕Fin 3)→ℝ) : Set (Space d) :=
  {z|‖z‖<v (.inr 0) ∧ v (.inr 1)<margin s (signValues P (v∘Sum.inl) z) ∧
    |err s (signValues P (v∘Sum.inl) z)|<v (.inr 2)}
theorem norm_lt_form {α:Type} {U:Set (α→ℂ)} {z:α→Space d} {R:α→ℝ}
    (hz:V false U z) (hR:T false U R) : Form false U (fun a=>‖z a‖<R a) := by
  apply ((Uniform.lt (Uniform.c 0) hR).conj (Form.all (fun a i=>dist (z a i) 0<R a) (fun i=>Uniform.close (hz i) (Uniform.c 0) hR))).congr
  intro a;constructor
  · rintro ⟨pos,h⟩;exact (pi_norm_lt_iff pos).mpr (fun i=>by simpa using h i)
  intro h;have hr:0<R a:=(norm_nonneg _).trans_lt h
  exact ⟨hr,fun i=>by simpa using ((pi_norm_lt_iff hr).mp h i)⟩
theorem tube_format (s:Fin k→Fin 3) (P:Fin k→ParamPoly I d) : Format false (tubeTest s P) := by
  apply format_of;intro α U q z hq hz
  let u:=fun a=>signValues P (q a ∘ Sum.inl) (z a)
  have hu (i):T false U (fun a=>u a i):=read_term (P i) (fun l=>hq (.inl l)) hz
  have const_if (t:Prop) : Form false U (fun _:α=>t) := by
    by_cases h:t
    · exact ((Uniform.eq (Uniform.c 0) (Uniform.c 0))).congr (fun _=>by simp [h])
    exact ((Uniform.eq (Uniform.c 0) (Uniform.c 0)).neg).congr (fun _=>by simp [h])
  have m : Form false U (fun a=>q a (.inr 1)<margin s (u a)) := by
    apply ((Uniform.lt (hq (.inr 1)) (Uniform.c 1)).conj (Form.all _ (fun i=>
      (Uniform.imp (const_if (s i=0)) (Uniform.lt (hq (.inr 1)) (Uniform.sub (Uniform.c 0) (hu i)))).conj
      (Uniform.imp (const_if (s i=2)) (Uniform.lt (hq (.inr 1)) (hu i)))))).congr
    intro a;rw [margin_lt];simp
  have e : Form false U (fun a=>|err s (u a)|<q a (.inr 2)) := by
    apply ((Uniform.lt (Uniform.c 0) (hq (.inr 2))).conj (Form.all _ (fun i=>
      Uniform.imp (const_if (s i=1)) (Uniform.close (hu i) (Uniform.c 0) (hq (.inr 2)))))).congr
    intro a;rw [abs_of_nonneg (err_nonneg ..),err_lt];simp [Real.norm_eq_abs]
  exact (norm_lt_form hz (hq (.inr 0))).conj (m.conj e)

theorem tag_closure [Fintype I] {B:S→Set (Space d)} (hb:CutPieces B)
    (P:Fin k→ParamPoly I d) (tag:Fin k→Fin 3) :
    ∃K,∀s q,PieceCover K {z∈closure (B s) | ∀i,sgn3 (readPoly (P i) q z)=tag i} := by
  obtain ⟨K,H⟩:=hb (tube_format tag P)
  refine ⟨K,fun s q=>?_⟩
  let f (z:Space d):=err tag (signValues P q z)
  let g (z:Space d):=margin tag (signValues P q z)
  have cont (i):Continuous (fun z=>readPoly (P i) q z):=eval_cont _
  have T : PieceCover K (slice (closure (B s)) f g) := by
    apply closure_slice (err_cont tag _ cont) (margin_cont tag _ cont)
    intro R a e _ _
    exact H s (Sum.elim q ![R,a,e])
  convert! T using 1
  ext z;exact and_congr_right fun _=>signs_ok tag (signValues P q z)

/-- Charbonnel closure preserves uniformly finite connected components after
ALL further semialgebraic cuts, uniformly in both the original parameters and
the independent cut parameters. -/
theorem closure_cuts {B:S→Set (Space d)} (hb:CutPieces B) : CutPieces (fun s=>closure (B s)) := by
  classical
  intro I inst F hF
  obtain ⟨k,P,Q,H⟩:=Compile.signs_of_format hF
  choose K hK using fun t:{s:Fin k→Fin 3//Q s}=>tag_closure hb P t.val
  refine ⟨_,fun s q=>pieces_join (fun t=>hK t s q) ?_⟩
  ext z;constructor
  · rintro ⟨hs,hz⟩;apply mem_iUnion.mpr
    exact ⟨⟨_,(H (q,z)).mp hz⟩,hs,fun _=>rfl⟩
  intro hz;obtain ⟨t,hs,h⟩:=mem_iUnion.mp hz
  exact ⟨hs,(H (q,z)).mpr ((funext h).symm ▸ t.property)⟩
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel
end
