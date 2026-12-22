module
public import WeightedPhysicalIsolated16
public import WeightedPhysicalDepthCost16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory MvPolynomial
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 StrictCone StrictCone.Freeze15 Count.HP EACJensen16 EACJensen16.Raw16 BoundaryNet Block16
variable {n:ℕ}{V:Set (Point n)}
theorem actual_deficit_net (w:WeightedContact V)(v:Fin 2→ℝ)(inside:imagCenter v∈w.O)
    (code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v)):
    ∃K:ℝ≥0∞,K≠⊤∧∃O∈𝓝 (Freeze15.center v),IsOpen O ∧∀{b:ℕ}(H:Rows b n)(L:ℕ),
    (∀i j,(H*w.H) i j≠0→scaleWeights w j≤L)→∃ε:ℝ,0<ε ∧ ∃U∈𝓝 ((0:ℂ),imagCenter v),IsOpen U ∧
    ∀(F G:MvPolynomial (RawVars 3 n b) ℂ),∃cap:ℕ,∀{t:ℂ},t≠0→‖t‖≤1→
    ∀(D Y W:Set Plane),IsOpen D→TotallyBounded Y→
    let f:=flatRead (jointPhysical w) H F t;let g:=flatRead (jointPhysical w) H G t
    AnalyticOnNhd ℂ f D→AnalyticOnNhd ℂ g D→(∀p∈D,f p=0→¬f=ᶠ[𝓝 p]0)→
    ∀B:PatchBank f (regularCurve f D),∀r:ℝ,(0<r) → (8*r≤ε*‖t‖^L) →
    (∀p∈Y,closedBall p r⊆D ∧closedBall p r⊆W ∧ vecClock (t,p)∈O ∧ (t,pairVec p)∈U ∧
      f p=0 ∧g p=0∧(∀ᶠz in 𝓝 p,f z=0→g z=0→z=p))→
    ∃E:Finset Plane,(E:Set Plane)=Y ∧ (E.card:ℝ≥0∞)*(ENNReal.ofReal (r^2)*ballPay)≤cap*(K*B.area W):=by
  obtain ⟨K,kf,grid⟩:=physical_root_grid
  obtain ⟨O,oh,oo,pc⟩:=full_pitch_mass w v inside code
  refine ⟨K,kf,O,oh,oo,?_⟩;intro b H L ord
  obtain ⟨ε,ep,U,un,uo,pair⟩:=pc H L ord
  refine ⟨ε,ep,U,un,uo,?_⟩;intro F G
  obtain ⟨cap,cm⟩:=pair F G
  refine ⟨cap,?_⟩;intro t tn ts D Y W op tb f g af ag non B r rp pitch fit
  have hit(p)(m:p∈Y):p∈D:=(fit p m).1 (mem_closedBall_self rp.le)
  obtain ⟨T,sm,cost,covers⟩:=grid op af non B r rp tb (fun p m=>⟨(fit p m).1,(fit p m).2.2.2.2.1,(fit p m).2.1⟩)
  let Z(j:T):=Y∩cubePart j.val (4*r)
  have bound(j:T):∃E:Finset Plane,(E:Set Plane)=Z j∧E.card≤cap:=by
    apply full_mass_card (F:=f) (G:=g)
    · intro p m;have q:=(fit p m.1).2.2.2.2
      exact positive_isolated (full_point_normalization (af p (hit p m.1)) q.1 (non p (hit p m.1) q.1)).some (ag p (hit p m.1)) q.2.1 q.2.2
    · intro E es;let y:=planeHome.symm j.val
      apply cm tn ts (pairVec y) (fit _ (sm _ j.property)).2.2.2.1 E
      intro p pm;have h:=es pm;have e:dist p y≤8*r:=by
        have d:=encoded_dist ((cube_exact (by positivity : 0<4*r)).mp h.2);linarith
      have q:=(fit p h.1).2.2
      exact ⟨q.1,q.2.1,(pairVec_dist p y).trans (e.trans pitch),q.2.2.1,non p (hit p h.1) q.2.2.1⟩
  choose R eq card using bound
  let E:=Finset.univ.biUnion R
  have same:(E:Set Plane)=Y:=by
    ext p;constructor
    · intro pm;obtain ⟨j,_,m⟩:=Finset.mem_biUnion.mp pm;exact (show p∈Z j from eq j ▸ m).1
    · intro pm;obtain ⟨j,inside⟩:=covers p pm p (mem_closedBall_self rp.le)
      exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,show p∈(R j:Set Plane) from (eq j).symm ▸ (show p∈Z j from ⟨pm,inside⟩)⟩
  have ec:E.card≤T.card*cap:=calc _≤∑j:T,(R j).card:=Finset.card_biUnion_le
                                 _≤∑_j:T,cap:=Finset.sum_le_sum (fun j _=>card j)
                                 _=_:=by simp
  refine ⟨E,same,?_⟩
  calc _≤(T.card*cap:ℝ≥0∞)*(ENNReal.ofReal (r^2)*ballPay):=mul_le_mul_left (by exact_mod_cast ec) _
       _=cap*((T.card:ℝ≥0∞)*(ENNReal.ofReal (r^2)*ballPay)):=by ring
       _≤_:=mul_le_mul_right cost _
end EAC.ResultI.Weighted15.Divisor16
end
