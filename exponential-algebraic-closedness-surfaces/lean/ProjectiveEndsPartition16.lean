module
public import ProjectiveEndsFactor16
@[expose] public section
noncomputable section
open Polynomial Set Filter Topology
open scoped Classical
namespace EAC.ResultI.Pivot15.Ends
open StrictCone

theorem fibre_partition (P:Polynomial BasePoly)(mon:P.Monic)
    (A B:Set (Vec 2 × ℂ))(dis:Disjoint A B)(u:Vec 2)
    (cover:∀t,(specializeAt P u).eval t=0→(u,t)∈A∪B)
    (reg:∀t,(specializeAt P u).eval t=0→(specializeAt P u).derivative.eval t≠0):
    fibreFactor P A u*fibreFactor P B u=specializeAt P u:=by
  let p:=specializeAt P u
  have nz:p≠0:=(mon.map _).ne_zero
  have nd:p.roots.Nodup:=by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro t;rw [count_roots];by_contra! h
    have bad:=(one_lt_rootMultiplicity_iff_isRoot nz).mp h
    exact reg t bad.1 bad.2
  have de:Disjoint (selected P A u) (selected P B u):=Finset.disjoint_left.mpr (fun _ a b=>
    Set.disjoint_left.mp dis (Finset.mem_filter.mp a).2 (Finset.mem_filter.mp b).2)
  have union:selected P A u∪selected P B u=p.roots.toFinset:=by
    ext t;unfold selected
    simp only [Finset.mem_union,Finset.mem_filter,Multiset.mem_toFinset];constructor
    · rintro (⟨r,_⟩|⟨r,_⟩);exacts [r,r]
    · intro r;rcases cover t ((mem_roots nz).mp r) with a|b;exact Or.inl ⟨r,a⟩;exact Or.inr ⟨r,b⟩
  change (∏t∈selected P A u, (X-C t))*(∏t∈selected P B u,(X-C t))=p
  rw [←Finset.prod_union de,union]
  change (p.roots.toFinset.val.map (X-C ·)).prod=p
  rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr nd]
  exact ((IsAlgClosed.splits p).eq_prod_roots_of_monic (mon.map _)).symm

def farGrid (R:ℝ)(i:ℕ):ℂ:=((|R|+1+(i:ℝ):ℝ):ℂ)
theorem farGrid_inj (R:ℝ):Function.Injective (farGrid R):=by
  intro i j e;have u:=Complex.ofReal_injective e;exact_mod_cast add_left_cancel u
theorem farGrid_far (R:ℝ)(i:ℕ):R<‖farGrid R i‖:=by
  rw [farGrid,Complex.norm_real,Real.norm_of_nonneg (by positivity)];linarith [le_abs_self R,Nat.cast_nonneg (α:=ℝ) i]
theorem exterior_zero (R:ℝ)(D:BasePoly)(dn:D≠0)(p:BasePoly)
    (zero:∀u,exterior R u→MvPolynomial.eval u D≠0→MvPolynomial.eval u p=0):p=0:=by
  have prod:D*p=0:=by
    apply MvPolynomial.funext_set (fun _=>range (farGrid R)) (fun _=>Set.infinite_range_of_injective (farGrid_inj R))
    intro u hu
    obtain ⟨i,ei⟩:=hu 0 trivial
    have ext:exterior R u:=Or.inl (ei ▸ farGrid_far R i)
    rw [map_mul,map_zero];by_cases nz:MvPolynomial.eval u D=0;exact mul_eq_zero_of_left nz _
    exact mul_eq_zero_of_right _ (zero u ext nz)
  exact (mul_eq_zero.mp prod).resolve_left dn
theorem exterior_eq (R:ℝ)(D:BasePoly)(dn:D≠0)(P Q:Polynomial BasePoly)
    (same:∀u,exterior R u→MvPolynomial.eval u D≠0→specializeAt P u=specializeAt Q u):P=Q:=by
  apply Polynomial.ext;intro i;apply sub_eq_zero.mp (exterior_zero R D dn _ ?_)
  intro u hu nz;have h:=congrArg (fun z:ℂ[X]=>z.coeff i) (same u hu nz)
  change MvPolynomial.eval u (P.coeff i-Q.coeff i)=0
  rw [map_sub];exact sub_eq_zero.mpr (by simpa only [specializeAt,coeff_map] using h)
end EAC.ResultI.Pivot15.Ends
end
