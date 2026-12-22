module
public import TropicalSymmetricFactors15
@[expose] public section
noncomputable section
open Set Metric Filter Topology Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Curve15

def openCurve (P:PlaneEq) (S:Finset ℂ):Set (ℂ × ℂ):={w|w.1∉S ∧ (slice P w.1).eval w.2=0}

theorem product_chosen (P:PlaneEq) (mon:P.Monic) (L:(ℂ × ℂ)→Prop) (x:ℂ)
    (reg:∀y,(slice P x).eval y=0→(slice P x).derivative.eval y≠0):
    chosenFactor P L x * chosenFactor P (fun w=>¬L w) x=slice P x:=by
  classical
  let p:=slice P x
  have distinct:=Toric16.Kummer.nodup_simple p reg
  rw [chosenFactor,chosenFactor,Finset.prod_filter_mul_prod_filter_not]
  change ((p.roots.toFinset.val.map fun y=>X-C y).prod:Polynomial ℂ)=p
  rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr distinct]
  exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq (mon.map _) IsAlgClosed.card_roots_eq_natDegree

theorem no_split {P:PlaneEq} (mon:P.Monic) (irr:Irreducible P) (S:Finset ℂ) (L:(ℂ × ℂ)→Prop)
    (reg:∀x∉S,∀y,(slice P x).eval y=0→(slice P x).derivative.eval y≠0)
    (loc:∀x∉S,∀y,(slice P x).eval y=0 → ∀ᶠ w in 𝓝 (x,y),(slice P w.1).eval w.2=0→(L w↔L (x,y))):
    (∀w∈openCurve P S,L w) ∨ (∀w∈openCurve P S,¬L w):=by
  classical
  obtain ⟨A,ha⟩:=factor_polynomial mon S L reg loc
  obtain ⟨B,hb⟩:=factor_polynomial mon S (fun w=>¬L w) reg (fun x nx y hy=>(loc x nx y hy).mono fun w h hw=>(h hw).not)
  have eq:P=A*B:=by
    apply Polynomial.ext;intro j
    apply Polynomial.eq_of_infinite_eval_eq
    apply S.finite_toSet.infinite_compl.mono
    intro x nx
    have ee:slice P x=slice (A*B) x:=by
      change _=Polynomial.map (evalRingHom x) (A*B)
      rw [Polynomial.map_mul];change _=slice A x*slice B x
      rw [ha _ nx,hb _ nx,product_chosen _ mon _ _ (reg x nx)]
    change (P.coeff j).eval x = ((A*B).coeff j).eval x
    simpa only [slice,coeff_map,coe_evalRingHom] using congrArg (fun p:Polynomial ℂ=>p.coeff j) ee
  have unit_absent (Q:PlaneEq) (L':(ℂ × ℂ)→Prop) (hQ:∀x∉S,slice Q x=chosenFactor P L' x)
      (unit:IsUnit Q) :∀w∈openCurve P S,¬L' w:=by
    intro w hw yes
    have zero:(slice Q w.1).eval w.2=0:=by
      rw [hQ _ hw.1,chosenFactor,eval_prod]
      apply Finset.prod_eq_zero (i:=w.2)
      · exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots (show slice P w.1≠0 from (mon.map _).ne_zero)).mpr hw.2),yes⟩
      · simp
    have u:=unit.map ((evalRingHom w.2).comp (mapRingHom (evalRingHom w.1)))
    exact u.ne_zero zero
  rcases irr.isUnit_or_isUnit eq with u|v
  · exact Or.inr (unit_absent A L ha u)
  · exact Or.inl (fun w hw=>Classical.not_not.mp (unit_absent B (fun w=>¬L w) hb v w hw))

/-- An irreducible monic plane curve remains Euclidean-connected over
the complement of any finite set containing its branch values. No
analytic connectedness or transitive-monodromy premise. -/
theorem preconnected (P:PlaneEq) (mon:P.Monic) (irr:Irreducible P) (S:Finset ℂ)
    (reg:∀x∉S,∀y,(slice P x).eval y=0→(slice P x).derivative.eval y≠0):
    IsPreconnected (openCurve P S):=by
  classical
  apply isPreconnected_iff_subset_of_disjoint_closed.mpr;intro U V cu cv cover dis
  have excl (w) (hw:w∈openCurve P S) (hu:w∈U) (hv:w∈V):False:=by
    have h:w∈openCurve P S ∩ (U∩V):=⟨hw,hu,hv⟩;rw [dis] at h;exact h
  have loc (x) (nx:x∉S) (y) (r:(slice P x).eval y=0):
      ∀ᶠ w in 𝓝 (x,y),(slice P w.1).eval w.2=0→(w∈U ↔ (x,y)∈U):=by
    have w0:(x,y)∈openCurve P S:=⟨nx,r⟩
    have co:∀ᶠ w:ℂ × ℂ in 𝓝 (x,y),w.1∉S:=(continuous_fst (X:=ℂ) (Y:=ℂ)).continuousAt (x:=(x,y)) |>.tendsto.eventually (S.finite_toSet.isClosed.isOpen_compl.mem_nhds (x:=x) nx)
    by_cases yes:(x,y)∈U
    · filter_upwards [co,cv.isOpen_compl.mem_nhds (excl _ w0 yes)] with w nw nv hw
      exact iff_of_true ((cover ⟨nw,hw⟩).resolve_right nv) yes
    · filter_upwards [cu.isOpen_compl.mem_nhds yes] with w nu _;exact iff_of_false nu yes
  rcases no_split mon irr S (·∈U) reg loc with a|b
  · exact Or.inl a
  · exact Or.inr (fun w hw=>(cover hw).resolve_left (b w hw))

end EAC.ResultI.StrictCone.Curve15
end
