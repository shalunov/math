module
public import ECCountFullGerm16
public import ECCountGuardedCloud16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MvPolynomial
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Toric16 Toric16.FiniteAtlas Toric16.General16 Normal14
open StrictCone.Trace16 Weighted15
variable {n d:ℕ}{A W:Set (Point n)}
theorem nested_equal_affine {C:Set (Point n)} {e:ℕ} (am:Model A d)(cm:Model C e)(sub:A⊆C)(cap:e≤d):
    affine A=affine C:=by
  have inc:affine A⊆affine C:=by
    intro y hy f fp vanish
    apply hy f fp
    rintro z ⟨t,⟨p,pa,rfl⟩,rfl⟩
    exact vanish _ ⟨_,⟨p,sub pa,rfl⟩,rfl⟩
  by_contra ne
  have low:=proper_subvariety_degree (chart_prime_gen am (fun _=>false)) (chart_prime_gen cm (fun _=>false)) (ssubset_of_subset_of_ne inc ne)
  change Algebra.trdeg ℂ (CoordRing (chartVar A (fun _=>false))) < Algebra.trdeg ℂ (CoordRing (chartVar C (fun _=>false))) at low
  rw [chart_degree_gen am _,chart_degree_gen cm _] at low
  exact (not_lt_of_ge (show (e:Cardinal)≤(d:Cardinal) by exact_mod_cast cap)) low

/-- Finite nontrivial marks on one full-dimensional component of a possibly
reducible original W. They discard all other branches not contained in the
chosen component, but do not discard the chosen component itself. -/
theorem component_marks (cl:ClosedG W)(fixed:∀p∈W,p.1=0)(up:¬AtLeast W Prod.snd (d+1))
    (sub:A⊆W)(am:Model A d):
    ∃k:ℕ,∃f:Fin k→Vec n→ℂ,(∀i,Poly (f i)) ∧(∀i,∃p∈A,f i p.2≠0) ∧
      ∀y,(0,y)∈W→(∀i,f i y≠0)→y∈affine A:=by
  classical
  obtain ⟨C,cs,cov⟩:=finite_closed_components W cl
  let I:Type:={B:Set (Point n)//B∈C}
  have inc(i:I):i.val⊆W:=fun p hp=>cov ▸ mem_iUnion₂.mpr ⟨_,i.2,hp⟩
  have chooseM(i:I):∃f:Vec n→ℂ,Poly f ∧(∃p∈A,f p.2≠0) ∧∀y,(0,y)∈i.val→f y≠0→y∈affine A:=by
    by_cases incl:A⊆i.val
    · obtain ⟨e,ed,model⟩:=intrinsic_model (cs _ i.2).1 (cs _ i.2).2 ⟨0,fun z hz=>fixed z (inc i hz)⟩ (fun bad=>up (by
        obtain ⟨j,dom⟩:=bad;exact ⟨j,fun f hf vanish=>dom f hf (fun p hp=>vanish p (inc i hp))⟩))
      have eq:=nested_equal_affine am model incl ed
      obtain ⟨z,hz⟩:=am.irred.1
      exact ⟨fun _=>1,Poly.c _,⟨z,hz,one_ne_zero⟩,fun y hy _=>eq ▸ tmem ⟨(0,y),hy,rfl⟩⟩
    · obtain ⟨p,pa,out⟩:=not_subset.mp incl
      have nq:=mt ((cs _ i.2).1.2 p (am.closed.1 _ pa)) out
      push Not at nq;obtain ⟨h,hp,van,nz⟩:=nq
      let f:Vec n→ℂ:=fun z=>h (Sum.elim (0:Vec n) z)
      have fp:Poly f:=hp.comp _ (fun j=>by cases j with | inl j=>exact .c _ | inr j=>exact .x _)
      have anchor:p.1=0:=fixed _ (sub pa)
      have live:f p.2≠0:=by change h (Sum.elim (0:Vec n) p.2)≠0;simpa [coords,anchor] using nz
      exact ⟨f,fp,⟨p,pa,live⟩,fun y hy hz=>(hz (van (0,y) hy)).elim⟩
  choose f fp live avoid using chooseM
  let e:=Fintype.equivFin I
  refine ⟨_,fun j=>f (e.symm j),fun j=>fp _,fun j=>live _,fun y wy fy=>?_⟩
  obtain ⟨B,memB,hit⟩:=mem_iUnion₂.mp (cov ▸ wy)
  let i:I:=⟨B,memB⟩
  exact avoid i y hit (by simpa only [Equiv.symm_apply_apply] using fy (e i))
end EAC.ResultI.Phase15
end

