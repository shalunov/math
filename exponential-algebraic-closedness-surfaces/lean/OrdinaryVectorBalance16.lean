module
public import OrdinaryFluxMoment16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Toric16.General16
variable {d n e:ℕ} {W:Set (Point n)}
def vectorFlux (J:Finset (Branch d n)) (c:Branch d n→ℕ) (o u:WeightCone d) (p:WeightCone n):WeightCone n:=
   ∑j∈J,if j o=p then (c j:ℝ) • j u else 0

theorem probe_flux (J:Finset (Branch d n)) (o u:WeightCone d) (p:WeightCone n)(a:Fin n→ℕ)
    (seps:∀j∈J,probe a (j o)=probe a p→j o=p):
    ∃l h:ℝ,(∀j∈J,probe a (j o)≠l) ∧ (∀j∈J,probe a (j o)≠h) ∧
      ∀c:Branch d n→ℕ,upperFlux J c a l o u-upperFlux J c a h o u=probe a (vectorFlux J c o u p):=by
  let s:=probe a p
  have each (j)(jf:j∈J):∀ᶠt:ℝ in 𝓝[>] 0,j o=p ∨ probe a (j o)<s-t ∨ s+t<probe a (j o):=by
    by_cases eq:j o=p
    · exact Eventually.of_forall fun _=>Or.inl eq
    have ne:probe a (j o)≠s:=fun e=>eq (seps _ jf e)
    rcases lt_or_gt_of_ne ne with lo|hi
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr lo))] with t (lt:t<s-probe a (j o));exact Or.inr (Or.inl (by linarith))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hi))] with t (lt:t<probe a (j o)-s);exact Or.inr (Or.inr (by linarith))
  obtain ⟨t,all,tpos⟩:=((J.eventually_all.mpr each).and (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] 0)).exists
  change 0<t at tpos
  have zs (j)(h:j∈J):probe a (j o)≠s-t ∧ probe a (j o)≠s+t:=by
    rcases all j h with eq|l|u
    · rw [eq];change s≠s-t ∧ s≠s+t;constructor <;> linarith
    · exact ⟨l.ne,by linarith⟩
    exact ⟨by linarith,u.ne'⟩
  refine ⟨s-t,s+t,fun j m=>(zs j m).1,fun j m=>(zs j m).2,fun c=>?_⟩
  simp only [upperFlux,vectorFlux,←Finset.sum_sub_distrib,←probeMap_val,map_sum]
  apply Finset.sum_congr rfl;intro j jf
  rcases all j jf with eq|l|h
  · simp only [eq,if_true,map_smul,smul_eq_mul,probeMap_val,show s-t<probe a p by change s-t<s;linarith,if_pos,show ¬s+t<probe a p by change ¬s+t<s;linarith,if_false,sub_zero]
  · have ne:j o≠p:=by intro eq;rw [eq] at l;change s<s-t at l;linarith
    simp only [probeMap_val,if_neg l.not_gt,if_neg (show ¬s+t<probe a (j o) by linarith),if_neg ne,map_zero,sub_zero]
  have ne:j o≠p:=by intro eq;rw [eq] at h;change s+t<s at h;linarith
  simp only [probeMap_val,if_pos h,if_pos (show s-t<probe a (j o) by linarith),if_neg ne,map_zero,sub_self]

/-- Exact vector-valued balancing of the original positive tropical sheet
counts, separately at EVERY ambient cluster above a generic facet basepoint.
This is stronger than preservation of the total scalar degree. -/
theorem vector_balance (m:Model W e) (L:Layout W d) (ih:Fin d) (o:WeightCone d) (r:Fin d→ℕ)
    (move:mobile o (direction r)) (cp cm:Branch d n→ℕ)
    (sp:Stable L o (direction r) cp) (sm:Stable L o (-(direction r)) cm) (p:WeightCone n):
    vectorFlux L.jets cp o (direction r) p=vectorFlux L.jets cm o (direction r) p:=by
  let x:=vectorFlux L.jets cp o (direction r) p
  let y:=vectorFlux L.jets cm o (direction r) p
  let S:=insert x (insert y (insert p (L.jets.image (fun j=>j o))))
  obtain ⟨a,inj⟩:=full_probe S
  apply inj (show x∈S from by simp [S]) (show y∈S from by simp [S])
  obtain ⟨l,h,off,above,read⟩:=probe_flux L.jets o (direction r) p a (fun j jf=>inj (by change j o∈S;exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ jf)))) (by simp [S]))
  rw [←read cp,←read cm,flux_equal m L ih o r move cp cm sp sm a l off,flux_equal m L ih o r move cp cm sp sm a h above]

end EAC.ResultI.StrictCone.Newton16
end
