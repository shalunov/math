module
public import ClipSegment14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Uniform.Ruled
open Geo

theorem atlas_of_packs {n r L K : ℕ} {E : Set (Set (Space n))} (hr : 0 < r)
    (hE : ∀ Y ∈ E, Pack r L K Y) : OnBox n r E := by
  obtain ⟨B,hB⟩ := profile_jet hr L
  refine ⟨K,B,fun Y hy => ?_⟩
  obtain ⟨D,hD⟩ := hE Y hy
  refine ⟨fun i u j => (D i).val j 0 ((u 0)^r),fun i j => hB _ ((D i).property j),?_⟩
  intro x hx
  obtain ⟨i,t,ht,he⟩ := hD x hx
  obtain ⟨v,hv,rfl⟩ := power_onto hr ht
  exact ⟨i,fun _ => v,fun _ => hv,funext he⟩

/-- Full scaled parent for closed segments swept by a semialgebraic curve of
paired endpoints, without any bounds on endpoints or on coefficients.
The fixed K is independent of the member, scale (including zero), clipping
facets, and individual monomial. Additional restrictions on X are allowed. -/
theorem scaled_segments_of_scalar {b : Bool} {n m : ℕ}
    {E : Set (Set (Space m))} {A : Set (Set (Space n))}
    (u : Scalar b) (lo hi : Fin n → Option (Fin m)) (hF : Family b E)
    (hd : ∀ Y ∈ E, DimLE 1 Y) (hA : ∀ X ∈ A, ∃ Y ∈ E, X ⊆ segments lo hi Y) (w : ℕ) :
    ImageCharts 2 (order 2 w) A (powers (p := 2) (b := side 2 w)) := by
  classical
  obtain ⟨I,inst,F,hf,rep⟩ := hF
  obtain ⟨D,f,hf',hcov⟩ := param_curves u (F := F) hf
  let r := order 2 w
  have hr : 0 < r := by unfold r order; omega
  let C := fun (k : Fin D) (d : Option I → ℝ) t => endpoints lo hi (d none) (f k (d ∘ some) t)
  let T := fun k d => Span (C k d) (fun t => inBox (C k d t))
  choose L hL using fun k => boxed u (f := C k) (endpoints_curve lo hi (hf' k)) r
  let P := fun (d : Option I → ℝ) => {z | ∃ k, z ∈ T k d}
  have hpack (d : Option I → ℝ) : Pack r (speed (n+n)) (∑ k,L k) (P d) :=
    Pack.merge (fun k => T k d) L le_rfl (fun k => hL k d) (fun _ hz => hz)
  have hp : OnBox (n+n) r (range P) := by
    apply atlas_of_packs hr
    rintro _ ⟨d,rfl⟩
    exact hpack d
  let a : Fin n → Option (Fin (n+n)) := fun j => some (Fin.castAdd n j)
  let b' : Fin n → Option (Fin (n+n)) := fun j => some (Fin.natAdd n j)
  let S : Set (Set (Space n)) := {X | ∃ d, X = segments a b' (P d)}
  have hS : ∀ X ∈ S, ∃ Y ∈ range P, X ⊆ segments a b' Y := by
    rintro _ ⟨d,rfl⟩
    exact ⟨_,mem_range_self _,Subset.rfl⟩
  obtain ⟨K,B,hK⟩ := of_curve_atlas a b' hp hS
  obtain ⟨M,hM⟩ := features_jet n 2 (side 2 w) r B
  let J := Fin K × Grid 2 M
  let e := Fintype.equivFin J
  refine ⟨Fintype.card J,?_⟩
  intro X hx H
  obtain ⟨Y,hY,hsub⟩ := hA X hx
  obtain ⟨d,ed⟩ := rep Y hY
  let q : Option I → ℝ := fun i => i.elim H d
  obtain ⟨g,hg,hg'⟩ := hK _ (show segments a b' (P q) ∈ S from ⟨q,rfl⟩)
  let v := fun i u (j : Features n 2 (side 2 w)) => monomial j.1 (g i u) j.2
  refine ⟨fun l => v (e.symm l).1 ∘ tile (e.symm l).2,
    fun l => small_chart (hM _ (hg _)) _,?_⟩
  intro x hX hfeat
  obtain ⟨z,hz,t,ht,et⟩ := hsub hX
  obtain ⟨k,s,hs,es⟩ := hcov d (ed ▸ hd _ hY) z (ed ▸ hz)
  let y : Space n := fun j => x j/H
  have he : blend lo hi H z t = y := funext (fun j => congrArg (· / H) (et j))
  have ht' : t ∈ good lo hi H z := ⟨ht,he ▸ feature_box hfeat⟩
  obtain ⟨hb,v',hv,ev⟩ := clipped ht'
  have hz' : endpoints lo hi H z ∈ P q := by
    refine ⟨k,s,hs,?_,?_⟩
    · change inBox (endpoints lo hi H (f k d s))
      rw [es]
      intro j
      refine Fin.addCases ?_ ?_ j
      · intro i
        simpa only [endpoints,Fin.append_left] using hb false i
      intro i
      simpa only [endpoints,Fin.append_right] using hb true i
    change endpoints lo hi H (f k d s) = endpoints lo hi H z
    rw [es]
  obtain ⟨i,p,hp',eg⟩ := hg' y (show y ∈ segments a b' (P q) from
    ⟨_,hz',v',hv,fun j => by simpa only [a,b',slot,Option.elim_some,endpoints,
      Fin.append_left,Fin.append_right,← he] using ev j⟩)
  obtain ⟨tile',p',hp'',ec⟩ := tiles_cover M hp'
  refine ⟨e (i,tile'),p',hp'',?_⟩
  simp only [e.symm_apply_apply,Function.comp_apply,v,ec,eg]
  rfl

theorem scaled_segments {n m : ℕ} {E : Set (Set (Space m))} {A : Set (Set (Space n))}
    (lo hi : Fin n → Option (Fin m)) (hF : Family false E)
    (hd : ∀ Y ∈ E, DimLE 1 Y) (hA : ∀ X ∈ A, ∃ Y ∈ E, X ⊆ segments lo hi Y) (w : ℕ) :
    ImageCharts 2 (order 2 w) A (powers (p := 2) (b := side 2 w)) :=
  scaled_segments_of_scalar scalar_false lo hi hF hd hA w
end EAC.ResultI.Count.HP.Uniform.Ruled
end
