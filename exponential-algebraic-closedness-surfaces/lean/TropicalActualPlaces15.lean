module
public import TropicalValuativePoints15
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.StrictCone
open Count.HP.Path.Relative
variable {n:ℕ} {K:Type} [Field K] [Algebra ℂ K] {W:Set (Point n)}
 {q:(Point n→ℂ)→ₐ[ℂ] K} {J:Type} [Fintype J]

private theorem eval_unit_prod {R F:Type} [CommRing R] [Field F] [Algebra ℂ R] [Algebra ℂ F]
    (e:R→ₐ[ℂ]F) (u:Fin n→Rˣ) (a:Row n) :
    e (↑(∏i,u i^a i):R) = ∏i,(e (u i))^a i := by
  let f:=Units.map e.toMonoidHom
  change ((f (∏i,u i^a i):Fˣ):F)=_
  simp only [map_prod,map_zpow,Units.coe_prod,Units.val_zpow_eq_zpow_val]
  rfl

/-- Any prescribed finite family of character inequalities in the maximal
ideal of a common valuation is physically realized on the original W,
at arbitrarily small common positive modulus. -/
theorem actual_character_small (hc:ClosedG W) (hq:Generic W q) (a:J→Row n)
    (V:ValuationSubring K) (consts:∀c:ℂ,algebraMap ℂ K c∈V)
    (van:∀j,(genericCharacter hc hq).val (a j)∈V.nonunits) (δ:ℝ) (pos:0<δ) :
    ∃p∈W,∀j,‖chi (a j) p.2‖<δ := by
  classical
  let x (i:Coord n):=q (fun p=>coords p i)
  let z (i:Coord n):=if x i=0 then 1 else x i
  have nz (i):z i≠0:=by dsimp [z];split <;> simp_all
  obtain ⟨S⟩:= small_complex_place V consts z nz _ van δ pos
  choose u hu using S.unit
  let raw (i:Coord n):S.R:=if x i=0 then 0 else ↑(u i)
  have inj (i):S.emb (raw i)=x i:=by
    dsimp only [raw];split_ifs with h
    · rw [map_zero,h]
    · simpa [z,h] using hu i
  have un (i:Fin n):x (.inr i)≠0:=generic_nonzero hq (fun p hp=>hc.1 p hp i)
  have uy (i:Fin n):raw (.inr i)=(u (.inr i):S.R):=by simp [raw,un]
  let p:Point n := (fun i=>S.eval (raw (.inl i)),fun i=>S.eval (raw (.inr i)))
  have coord (i:Coord n) : coords p i = S.eval (raw i) := by cases i <;> rfl
  have inW:p∈W:=by
    apply hc.2
    · intro i;change S.eval (raw (.inr i))≠0;rw [uy]
      exact ((u (.inr i)).isUnit.map S.eval).ne_zero
    · intro F poly zero
      obtain ⟨Q,hQ⟩:=as_polynomial poly
      have eq:aeval x Q=0:=(q_eval q coords Q).symm.trans (hq.1 _ fun t ht=>(hQ _).symm.trans (zero t ht))
      have lift:aeval raw Q=0:=by
        apply S.inj;rw [map_zero,comp_aeval_apply];simpa only [inj] using eq
      rw [hQ,show coords p=fun i=>S.eval (raw i) from funext coord,←aeval_eq_eval,←comp_aeval_apply,lift,map_zero]
  refine ⟨p,inW,?_⟩
  intro j
  let U:S.Rˣ:=∏i,u (.inr i)^(a j i)
  have eu:S.emb ↑U=(genericCharacter hc hq).val (a j):=by
    rw [show S.emb ↑U = _ from eval_unit_prod S.emb (fun i=>u (.inr i)) (a j)]
    change _=∏i,(x (.inr i))^(a j i)
    simp only [←uy,inj]
  have valU:S.eval ↑U = chi (a j) p.2:=by
    rw [show S.eval ↑U = _ from eval_unit_prod S.eval (fun i=>u (.inr i)) (a j)]
    simp only [chi,p,uy]
  obtain ⟨r,hr,sm⟩:=S.small j
  rw [←valU,←S.inj (hr.trans eu.symm)]
  exact sm

end EAC.ResultI.StrictCone
end
