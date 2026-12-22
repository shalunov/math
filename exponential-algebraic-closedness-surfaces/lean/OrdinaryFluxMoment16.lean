module
public import OrdinarySideMass16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Normal14 Toric16.General16
variable {n d e:ℕ} {W:Set (Point n)}
theorem slide_neg (o u:WeightCone d)(t:ℝ):slide o (-u) t=slide o u (-t):=by simp [slide]
theorem flux_neg (J:Finset (Branch d n)) (c:Branch d n→ℕ)(a:Fin n→ℕ)(s:ℝ)(o u:WeightCone d):
    upperFlux J c a s o (-u) = -upperFlux J c a s o u:=by
  unfold upperFlux;rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro j hj
  split_ifs <;> simp [←probeMap_val,map_neg]
theorem side_read (m:Model W e) (L:Layout W d) (ih:Fin d) (o u:WeightCone d)
    (c:Branch d n→ℕ) (st:Stable L o u c) (a:Fin n→ℕ) (s:ℝ)(clear:∀j∈L.jets,probe a (j o)≠s):
    ∃ε:ℝ,0<ε ∧ ∀t∈Ioo 0 ε,slide o u t∈genericRates d→
       profile L.h a (slide o u t) s=massSum L.jets c (fun x=>max s (probe a x)) o+t*upperFlux L.jets c a s o u:=by
  obtain ⟨ε,ep,all⟩:=(nhdsGT_basis (0:ℝ)).mem_iff.mp (st.and (mem_nhdsWithin_of_mem_nhds (local_flux L.jets c a s o u clear)))
  refine ⟨ε,ep,fun t ht gen=>?_⟩
  obtain ⟨U,ok⟩:=matching_exists m L.pos ih L.h L.C L.cp L.proper _ gen
  exact (weighted_profile L _ U ok a (all ht).1.1 c ((all ht).1.2 U ok) s).trans (all ht).2

/-- Conservation above any level that avoids the finitely many central
sheets. The two positive branch counts apply to *all* tests at once. -/
theorem flux_equal (m:Model W e) (L:Layout W d) (ih:Fin d) (o:WeightCone d) (r:Fin d→ℕ)
    (move:mobile o (direction r)) (cp cm:Branch d n→ℕ)
    (sp:Stable L o (direction r) cp) (sm:Stable L o (-(direction r)) cm)
    (a:Fin n→ℕ) (s:ℝ) (clear:∀j∈L.jets,probe a (j o)≠s):
    upperFlux L.jets cp a s o (direction r)=upperFlux L.jets cm a s o (direction r):=by
  let u:=direction r
  obtain ⟨p,pp,pos⟩:=side_read m L ih o u cp sp a s clear
  obtain ⟨q,qp,neg⟩:=side_read m L ih o (-u) cm sm a s clear
  obtain ⟨v,vp,off⟩:=clear_interval L.jets o u a s clear
  let ε:=min (min p q) v / 8
  have ep:0<ε:=div_pos (lt_min (lt_min pp qp) vp) (by norm_num)
  obtain ⟨t,tp,te,samples⟩:=generic_times o u move ε ep
  have lt1:8*t<p:=by dsimp [ε] at te;linarith [min_le_left (min p q) v,min_le_left p q]
  have lt2:8*t<q:=by dsimp [ε] at te;linarith [min_le_left (min p q) v,min_le_right p q]
  have lt3:8*t<v:=by dsimp [ε] at te;linarith [min_le_right (min p q) v]
  have gen1:baseRate o r (-3*t)∈genericRates d:=by simpa [u,slide_rate] using samples (-3) (by decide)
  have gen2:baseRate o r (-t)∈genericRates d:=by simpa [u,slide_rate] using samples (-1) (by decide)
  have gen3:baseRate o r t∈genericRates d:=by simpa [u,slide_rate] using samples 1 (by decide)
  have gen4:baseRate o r (3*t)∈genericRates d:=by simpa [u,slide_rate] using samples 3 (by decide)
  have free (j:ℝ)(hj:|j|≤v) (z)(zt:z∈Trop W) (eq:realRows L.frame z=baseRate o r j):probe a z≠s:=by
    obtain ⟨f,hm,mz⟩:=L.covers z zt
    rw [eq] at mz;rw [←mz,←slide_rate];exact off j hj _ hm
  have one:=cross_wall m L.pos ih L.h L.C L.cp L.proper o r a s (-3*t) (-t) t t tp (by linarith) (by linarith) (by ring)
      (by intro j hj;rcases hj with rfl|rfl|rfl;exact gen1;exact gen2;exact gen3)
      (by rintro j ⟨l,h⟩;apply free _ (abs_le.mpr ⟨by linarith,by linarith⟩))
  have two:=cross_wall m L.pos ih L.h L.C L.cp L.proper o r a s (-t) t (3*t) t tp (by linarith) (by linarith) (by ring)
      (by intro j hj;rcases hj with rfl|rfl|rfl;exact gen2;exact gen3;exact gen4)
      (by rintro j ⟨l,h⟩;apply free _ (abs_le.mpr ⟨by linarith,by linarith⟩))
  simp only [u,slide_neg,slide_rate,flux_neg] at neg pos
  have g1:=neg (3*t) ⟨by linarith,by linarith⟩ (by simpa only [neg_mul] using gen1)
  have g2:=neg t ⟨tp,by linarith⟩ gen2
  have g3:=pos t ⟨tp,by linarith⟩ gen3;have g4:=pos (3*t) ⟨by linarith,by linarith⟩ gen4
  simp only [neg_mul] at one g1 gen1
  exact mul_left_cancel₀ tp.ne' (show t*_ = t*_ by linarith only [one,two,g1,g2,g3,g4])
end EAC.ResultI.StrictCone.Newton16
end
