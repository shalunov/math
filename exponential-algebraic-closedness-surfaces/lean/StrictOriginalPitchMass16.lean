module
public import StrictPitchPair16
public import StrictPhysicalPointOrder16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1700000
open Set Filter Topology Algebra MvPolynomial Metric Real Function
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread StrictCone StrictCone.Freeze15 EACJensen16.Raw16 Divisor16 Phase15
variable {K:Type}[Field K][Algebra ℂ K]{n k m:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
def printedPlane (w:WeightedContact V)(A:Rows k n)(C:Rows m n)(f:LaurentOver (baseRing q A) m)(t:ℂ)(p:PhysPlane):ℂ:=
  physicalCut A C f (EAC.graph (restored w t (pairVec p)))
theorem original_pitch_mass (sf:Surface V)(w:WeightedContact V)(base:w.onBase)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)
    (A:Rows k n)(C:Rows m n)(f:LaurentOver (baseRing q (noneRows n)) k)(g:LaurentOver (baseRing q A) m):
    ∃ε:ℝ,0<ε ∧∃U∈𝓝 ((0:ℂ),imagCenter v),IsOpen U ∧∀ᶠu in 𝓝 v,∃ᶠs in 𝓝 u,∃O∈𝓝 (Freeze15.center s),IsOpen O ∧∃B:ℕ,
    ∀(t:ℂ),t≠0→‖t‖≤1→∀y:Vec 2,(t,y)∈U→∀(J:Type)[Fintype J](x:J→PhysPlane),Injective x→
      (∀j,Fin.cons t (pairVec (x j))∈O)→(∀j,(t,pairVec (x j))∈U)→(∀j,dist (pairVec (x j)) y≤ε*‖t‖^w.b)→
      let F:=printedPlane w (noneRows n) A f t;let G:=printedPlane w A C g t
      (∀j,Nonempty (FullSmoothAt F G (x j)))→(∀j,0<fullMass F G (x j))→∑j,fullMass F G (x j)≤B:=by
  classical
  obtain ⟨l,H,F₀,G₀,eq⟩:=pair_pitch (C:=C) f g
  have ord(i j)(_ : (H*w.H) i j≠0):scaleWeights w j≤w.b:=by unfold scaleWeights;split <;> first|exact w.gap.le|rfl
  obtain ⟨ε,ep,U,un,op,cov⟩:=pitch_branch_orders sf w base v vi H w.b ord (Fin.castAdd l) (Fin.natAdd l) F₀ G₀
  refine ⟨ε,ep,U,un,op,?_⟩;apply cov.mono;intro u hu;apply hu.mono;intro s hs
  obtain ⟨O,onb,oo,B,bound⟩:=hs;refine ⟨O,onb,oo,B,?_⟩
  intro t nt bt y uy J fi x xi xo xu near F G charts pos
  let ps:=pitchSlots H (restored w t y)
  have keys(i):ps (Fin.castAdd l i)=addMap H (restored w t y) i:=by simp [ps,pitchSlots]
  have old:fiberValue (jointPhysical w) H (Fin.castAdd l) (Fin.natAdd l) ps t F₀=F:=by
    funext h;have rd:=(eq (jointPhysical w) (restored w t y) (vecClock (t,h))).1
    simpa [fiberValue,F,printedPlane,jointPhysical,unpack,clock_cons,ps] using rd
  have new:fiberValue (jointPhysical w) H (Fin.castAdd l) (Fin.natAdd l) ps t G₀=G:=by
    funext h;have rd:=(eq (jointPhysical w) (restored w t y) (vecClock (t,h))).2
    simpa [fiberValue,G,printedPlane,jointPhysical,unpack,clock_cons,ps] using rd
  have bank:=bound t nt bt y uy ps keys J x xi (fun j=>by rw [clock_cons];exact xo j) xu near
  dsimp only at bank;rw [old,new] at bank
  let chart(j):FullSmoothAt F G (x j):=(charts j).some
  obtain ⟨dir,non,ats,cap⟩:=bank (fun j=>(chart j).vanish) (fun j=>(chart j).nonident)
  let slot:J ↪ Σj,Fin (ats j).size:=⟨fun j=>⟨j,⟨0,(ats j).nonempty⟩⟩,fun x y e=>congrArg Sigma.fst e⟩
  apply cap J slot (fun j=>fullMass F G (x j)) pos
  intro j
  let T:PointNormalization F (x j):=⟨dir j,non j,ats j⟩
  exact (chart j).order T ⟨0,(ats j).nonempty⟩ (pos j)
end EAC.ResultI.Weighted15.Block16
end
