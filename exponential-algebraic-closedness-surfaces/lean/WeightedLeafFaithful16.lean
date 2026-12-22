module
public import WeightedLeafCentred16
@[expose] public section
noncomputable section
open Set Matrix Algebra MvPolynomial Cardinal
namespace EAC.ResultI.Weighted15.Leaf16
open Count.HP.Path.Relative StrictCone
variable {n k:ℕ} {K:Type}[Field K][Algebra ℂ K] {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}
def FibreUpper (p:Point n)(A:Rows k n)(φ:OldRing q A→ₐ[ℂ]Mero.M):Prop:=
  ∀m (B:Rows m k),0<m→m≤k→Indep B→
    (∀i,φ (oldPair q A B i)=algebraMap ℂ Mero.M (coords (pairMap (B*A) p) i))→trdeg ℂ (tupleField A φ)≤(k-m:ℕ)
theorem extra_source_rank (T:IntermediateField ℂ Mero.M)(z:Mero.M)(mem:z∈T)(mov:Mero.D z≠0):
    (1:Cardinal)≤trdeg ℂ T:=by
  have t:Transcendental ℂ z:=StrictCone.Freeze15.Hol.transcendental_of_nonconstant _ (fun c e=>mov (e ▸ Mero.diff_const c))
  have old:Transcendental ℂ (⟨z,mem⟩:T):=fun a=>t (IsAlgebraic.algHom T.val a)
  have ind:AlgebraicIndependent ℂ (fun _:Unit=>(⟨z,mem⟩:T)):=algebraicIndependent_unique_type_iff.mpr old
  simpa using ind.cardinalMk_le_trdeg

/-- For *any actual meromorphic arc* through the jointly generic point,
one moving ambient coordinate forces the old ring to embed in its
meromorphic field. Only a single nonconstant arc is needed; no multi-
dimensional leaf rank is postulated. -/
theorem faithful_old_arc (hc:ClosedG V)(hq:Generic V q)(p:Point n)(A:Rows k n)(kp:0<k)
    (cap:trdeg ℂ (OldRing q A)≤(k+1:ℕ))
    (φ:OldRing q A→ₐ[ℂ]Mero.M)(cent:Centred p A φ)(up:FibreUpper p A φ)
    (nz:∀i,φ (mulRead q A i)≠0)
    (log:∀i,Mero.D (φ (mulRead q A i))=φ (mulRead q A i)*Mero.D (φ (addRead q A i)))
    (move:∃j,Mero.D (φ (oldBase q A j))≠0):Function.Injective φ:=by
  classical
  let x:=φ∘addRead q A
  let y:=φ∘mulRead q A
  let g(j):=Mero.D (x j)
  have fixed {m} (B:Rows m k)(mp:0<m)(mk:m≤k)(bi:Indep B)(rs:∀i,∑j,(B i j:Mero.M)*g j=0):
      trdeg ℂ (tupleField A φ)≤(k-m:ℕ):=
    up _ B mp mk bi (fixed_pair_on_arc hc hq p A φ cent nz log B rs)
  have non:g≠0:=by
    intro zero
    have bd:=fixed (1:Rows k k) kp le_rfl (by intro v;exact ⟨v,add_one v⟩) (by intro i;simp [zero])
    obtain ⟨j,mv⟩:=move
    have low:=extra_source_rank (tupleField A φ) (φ (oldBase q A j)) (IntermediateField.subset_adjoin _ _ (mem_range_self j)) mv
    simpa using low.trans bd
  obtain ⟨m,lt,B,bi,rs,b,li⟩:=independent_rows_and_coordinates g non
  have lin (c:Row (k-m))(h:Mero.D (∑j,(c j:Mero.M)*x (b j))=0):c=0:=by
    apply _root_.funext
    apply Fintype.linearIndependent_iff.mp li c
    simpa only [← zsmul_eq_mul,map_sum,map_zsmul,Function.comp_apply,g] using h
  let j:Fin (k-m):=⟨0,by omega⟩
  obtain ⟨t,ind⟩:=Mero.field_ax (h:=0) (x∘b) (y∘b) (fun i=>nz (b i)) (fun i=>log (b i)) lin j (li.ne_zero j)
  have zero:m=0:=by
    by_contra n
    have high:=independent_rank_uses_field (tupleField A φ) x y (fun i=>(contains_reads A φ i).1) (fun i=>(contains_reads A φ i).2) b t ind
    have bad:=high.trans (fixed B (Nat.pos_of_ne_zero n) lt.le bi rs)
    norm_cast at bad;omega
  apply (injective_iff_map_eq_zero φ).mpr
  intro a az
  by_contra na
  let select i:=Sum.elim (addRead q A∘b) (mulRead q A∘b) (t i)
  have im:AlgebraicIndependent ℂ (φ∘select):=by
    convert ind using 1
    funext i;change φ (Sum.elim _ _ (t i))=Sum.elim _ _ (t i);cases t i <;> rfl
  have bad:=(independent_kernel φ select im na az).cardinalMk_le_trdeg.trans cap
  rw [mk_option,mk_fin] at bad
  norm_cast at bad;omega
end EAC.ResultI.Weighted15.Leaf16
end
