module
public import SampledFrontier14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Block
variable {I J : Type} [Fintype I] [Fintype J]
def hard (G:J→ℝ×ℝ→ℝ) (E:I→ℝ×ℝ→ℝ) := {x|∃t,(∀j,0<G j (x,t)) ∧ ∀i,E i (x,t)=0}
def safe (G:J→ℝ×ℝ→ℝ) (E:I→ℝ×ℝ→ℝ) (d e:ℝ) (z:ℝ×ℝ) :=
  (∀j,d≤G j z) ∧ ∀i,|E i z|≤e
def strict (G:J→ℝ×ℝ→ℝ) (E:I→ℝ×ℝ→ℝ) (d e:ℝ) (z:ℝ×ℝ) :=
  (∀j,d<G j z) ∧ ∀i,|E i z|<e
theorem positive_in {P:ℝ→Prop} (h:∀ᶠ r in 𝓝 (0:ℝ),P r) : ∃r,0<r ∧ P r := by
  obtain ⟨l,u,hl,sub⟩:=mem_nhds_iff_exists_Ioo_subset.mp h;obtain ⟨r,hr,hu⟩:=exists_between hl.2
  exact ⟨r,hr,sub ⟨hl.1.trans hr,hu⟩⟩
theorem safe_closed (G:J→ℝ×ℝ→ℝ) (E:I→ℝ×ℝ→ℝ) (gc:∀j,Continuous (G j)) (ec:∀i,Continuous (E i))
    (x d:ℝ) : IsClosed {p:ℝ×ℝ|safe G E d p.1 (x,p.2)} := by
  change IsClosed ({p:ℝ×ℝ|∀j,d≤G j (x,p.2)} ∩ {p:ℝ×ℝ|∀i,|E i (x,p.2)|≤p.1})
  apply IsClosed.inter
  · simpa only [setOf_forall] using (isClosed_iInter (f:=fun j=>{p:ℝ×ℝ|d≤G j (x,p.2)})
      (fun j=>isClosed_le continuous_const ((gc j).comp (continuous_const.prodMk continuous_snd))))
  simpa only [setOf_forall] using (isClosed_iInter (f:=fun i=>{p:ℝ×ℝ | |E i (x,p.2)|≤p.1})
    (fun i=>isClosed_le (((ec i).comp (continuous_const.prodMk continuous_snd)).abs) continuous_fst))

/-- Uniform incidence perturbation is only required on a finite *output*
sample. Margins are chosen in the correct nested order: first cap the
positive witnesses; then keep a strictly positive gap for strict signs;
only then thicken all equalities on the same compact witness interval. -/
theorem finite_thicken (G:J→ℝ×ℝ→ℝ) (E:I→ℝ×ℝ→ℝ) (gc:∀j,Continuous (G j)) (ec:∀i,Continuous (E i))
    (s:Finset ℝ) : ∃R d e:ℝ,0<R ∧ 0<d ∧ 0<e ∧
      (∀x∈s,x∈hard G E → ∃t∈Icc (-R) R,strict G E d e (x,t)) ∧
      (∀x∈s,x∉hard G E → ∀t∈Icc (-R) R,¬safe G E d e (x,t)) := by
  classical
  let Y:=s.filter (·∈hard G E)
  have witnesses (y:↥Y) := (Finset.mem_filter.mp y.property).2
  choose w wg we using witnesses
  obtain ⟨R₀,hR⟩:=Finite.bddAbove_range (fun y:↥Y=>|w y|)
  let R:=max R₀ 1
  have positive : 0<R := zero_lt_one.trans_le (le_max_right ..)
  have cap (y:↥Y) : w y∈Icc (-R) R := abs_le.mp ((hR (mem_range_self y)).trans (le_max_left ..))
  have allD : ∀ᶠd in 𝓝 (0:ℝ),∀y:↥Y,∀j,d<G j (y,w y) := by
    exact eventually_all.mpr fun y=>eventually_all.mpr fun j=>gt_mem_nhds (wg y j)
  obtain ⟨d,hd,margin⟩:=positive_in allD
  have protect (x:↥s) : ∀ᶠe in 𝓝 (0:ℝ),x.val∉hard G E→∀t∈Icc (-R) R,¬safe G E d e (x,t) := by
    by_cases good:x.val∈hard G E
    · exact Eventually.of_forall (fun _ no=>(no good).elim)
    have closed:=safe_closed G E gc ec x d
    have all := isCompact_Icc (a:=-R) (b:=R) |>.eventually_forall_of_forall_eventually (x₀:=(0:ℝ))
      (P:=fun e t=>¬safe G E d e (x,t)) (fun t ht=>closed.isOpen_compl.mem_nhds (by
        rintro ⟨hh,he⟩
        exact good ⟨t,fun j=>hd.trans_le (hh j),fun i=>abs_nonpos_iff.mp (he i)⟩))
    exact all.mono fun _ h _=>h
  obtain ⟨e,he,allE⟩:=positive_in (eventually_all.mpr protect)
  refine ⟨R,d,e,positive,hd,he,?_,fun x hx hn=>allE ⟨x,hx⟩ hn⟩
  intro x hx hit
  let y:↥Y:=⟨x,Finset.mem_filter.mpr ⟨hx,hit⟩⟩
  exact ⟨w y,cap y,margin y,fun i=>by change |E i (y,w y)|<e;rw [we y i,abs_zero];exact he⟩
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Block
