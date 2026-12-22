module
public import WeightedCalibratedDepthNet16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 BoundaryNet Count.HP.Geo
theorem cube_exact {x:Plane}{mid:CR 2}{r:ℝ}(rp:0<r):x∈cubePart mid r↔∀i,|planeHome x i-mid i|≤r:=by
  change (∀i,|(planeHome x i-mid i)/r|≤1)↔_;simp [abs_div,abs_of_pos rp,div_le_iff₀ rp]
theorem code_lipschitz (x p:Plane)(i:Fin (2+2)):|planeHome x i-planeHome p i|≤dist x p:=by
  have h(j:Fin 2):‖pairVec x j-pairVec p j‖≤dist x p:=by
    rw [Prod.dist_eq];fin_cases j
    · apply (le_max_left .. : dist x.1 p.1≤_ ) |>.trans' ?_;rw [dist_eq_norm];rfl
    · apply (le_max_right .. : dist x.2 p.2≤_ ) |>.trans' ?_;rw [dist_eq_norm];rfl
  cases i using Fin.addCases with
  | left j=>change |(encode _ ) _-(encode _) _|≤_;simp only [encode,Fin.append_left,←Complex.sub_re]
            exact (Complex.abs_re_le_norm _).trans (h j)
  | right j=>change |(encode _ ) _-(encode _) _|≤_;simp only [encode,Fin.append_right,←Complex.sub_im]
             exact (Complex.abs_im_le_norm _).trans (h j)
theorem cube_radius {x p:Plane}{r:ℝ}(rp:0<r):
    dist x p≤r→x∈cubePart (planeHome p) r:=fun h=>(cube_exact rp).mpr fun i=>(code_lipschitz x p i).trans h
theorem cube_extent {x p:Plane}{r:ℝ}(rp:0<r)(m:x∈cubePart (planeHome p) r):dist x p≤2*r:=by
  simpa using encoded_dist ((cube_exact rp).mp m)
theorem physical_root_grid:
    ∃K:ℝ≥0∞,K≠⊤ ∧∀{F:Plane→ℂ}{U S W:Set Plane},IsOpen U→AnalyticOnNhd ℂ F U→
    (∀p∈U,F p=0→¬F=ᶠ[𝓝 p]0)→∀B:PatchBank F (regularCurve F U),∀ρ:ℝ,0<ρ→TotallyBounded S→
    (∀p∈S,closedBall p ρ⊆U∧F p=0∧closedBall p ρ⊆W)→
    ∃T:Finset (CR 2),(∀j∈T,planeHome.symm j∈S) ∧
    (T.card:ℝ≥0∞)*(ENNReal.ofReal (ρ^2)*(ENNReal.ofReal (2*Real.pi)*volume (ball (0:ℂ) 1)))≤K*B.area W ∧
    ∀p∈S,∀x∈closedBall p ρ,∃j:T,x∈cubePart j.val (4*ρ):=by
  obtain ⟨K,nk,low⟩:=physical_area_lower;refine ⟨K,nk,?_⟩;intro F U S W op af act B ρ rp tb fit
  obtain ⟨E,es,sp,cov⟩:=sparse_centers tb rp
  let T:=E.image planeHome
  have cnt:T.card=E.card:=Finset.card_image_of_injective _ planeHome.injective
  refine ⟨T,?_,?_,?_⟩
  · intro j jm;obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp jm;simpa using es pm
  · rw [cnt];apply count_area B.area MeasurableSet.univ E sp
    · intro p m;simpa only [inter_univ] using low op af act B rp (fit p (es m)).1 (fit p (es m)).2.1
    · intro p m;simpa only [inter_univ] using (fit p (es m)).2.2
  · intro p pm x xm;obtain ⟨q,qm,d⟩:=cov p pm
    refine ⟨⟨planeHome q,Finset.mem_image.mpr ⟨q,qm,rfl⟩⟩,cube_radius (by positivity) ?_⟩
    have e:dist x p≤ρ:=xm;linarith [dist_triangle x p q]
end EAC.ResultI.Weighted15.Divisor16
end
