module
public import TropicalSimultaneousFibre15
public import TropicalFacetNeighbors15
@[expose] public section
noncomputable section
open Set Cardinal Matrix Module
namespace EAC.ResultI.StrictCone
variable {k : ℕ} {V W Z:Set (Point (k+3))} {R:Point (k+3) → Prop}

theorem fibre_curve_dimensions {K:Type} [Field K] [Algebra ℂ K]
    (fib:FiberModel V R W) {q:(Point (k+3) → ℂ) →ₐ[ℂ] K} (hq:Generic W q)
    (P:Rows k (k+3)) (ranks:∀ {r} (C:Rows r (k+3)) (l:ℕ),
      CharDim Z C l ↔ ↑(l+k) ≤ (geom K).cRk (mySet q P ∪ mySet q C)) :
    AtLeast Z Prod.snd 1 ∧ ¬AtLeast Z Prod.snd 2 ∧
    ∀D:Rows (k+2) (k+3), Indep D → CharDim Z D 1 := by
  have upper : ¬AtLeast W Prod.snd (k+1+1):=by simpa using fib.codim.2
  have low : AtLeast W Prod.snd (k+1):=by simpa using fib.codim.1
  let I : Rows (k+3) (k+3):=1
  have idm (S:Set (Point (k+3))) (l:ℕ):CharDim S I l ↔ AtLeast S Prod.snd l:=by simp [CharDim,I]
  have iu:mySet q I=ran q Prod.snd:=by simp [mySet,I]
  have ir: (geom K).cRk (mySet q P ∪ mySet q I)=(geom K).cRk (ran q Prod.snd):=by
    rw [iu]
    apply le_antisymm
    · apply ((geom K).cRk_mono (b:=(geom K).closure (ran q Prod.snd)) ?_).trans (le_of_eq ((geom K).cRk_closure _))
      rintro x (⟨i,rfl⟩|hx)
      · exact character_closure fib.closed fib.irred.1 hq (P i)
      · exact (geom K).subset_closure _ (by simp [geom]) hx
    · exact (geom K).cRk_mono subset_union_right
  constructor
  · apply (idm Z 1).mp;apply (ranks I 1).mpr;rw [ir,Nat.add_comm]
    exact rank_low fib.closed hq (fun i=>signal_regular (raw (.inr i))) low
  constructor
  · intro hi
    have E: ((2+k:ℕ):Cardinal) ≤ ((k+1:ℕ):Cardinal):=((ranks I 2).mp ((idm Z 2).mpr hi)).trans (ir ▸ rank_bound hq upper)
    have bad : 2+k≤k+1:=by exact_mod_cast E
    omega
  · intro D di
    apply (ranks D 1).mpr
    rw [Nat.add_comm]
    apply le_trans _ ((geom K).cRk_mono subset_union_right)
    apply rank_low (F:=fun p=>monMap D p.2) fib.closed hq (fun i=>signal_regular (character (D i)))
    simpa [CharDim] using fib.defect (k+2) (by omega) (by omega) D di

theorem two_relative_rays (hc:ClosedG Z) (hir:Irred Z) (dim:AtLeast Z Prod.snd 1)
    (high:¬AtLeast Z Prod.snd 2) (proj:∀D:Rows (k+2) (k+3),Indep D→CharDim Z D 1) :
    ∃ u ∈ Trop Z, u ≠ 0 ∧ ∃ v ∈ Trop Z, ¬ ∃ t : ℝ, v = t • u := by
  classical
  obtain ⟨u,hu,hn⟩:=positive_tropical_weight hc hir dim
  refine ⟨u,hu,hn,?_⟩
  by_contra! hh
  obtain ⟨a,t,_,eq⟩:=integral_weight hc high hu hn
  have an:a≠0:=by intro az;apply hn;funext i;simp [eq,az]
  obtain ⟨D,di,perp⟩:=integer_line_equations a an
  have one (j:Fin (k+2)):wt (D j) u=0:=by
    have cast : (∑ i,((D j i):ℝ)*(a i:ℝ))=0:=by exact_mod_cast perp j
    simp only [wt,eq]
    calc ∑ i,(D j i:ℝ)*(t*(a i:ℝ))= t* (∑i,(D j i:ℝ)*(a i:ℝ)):=by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intros;ring
         _=0:=by rw [cast,mul_zero]
  have zero (j) (w) (hw:w∈Trop Z):wt (D j) w=0:=by obtain ⟨s,rfl⟩:=hh w hw;rw [wt_smul,one,mul_zero]
  choose c keep using fun j=>(constant_iff_trop_annihilator hc hir high (D j)).mpr (zero j)
  exact const_not_one (fun p hp=>funext fun j=>keep j p hp) (proj D di)

end EAC.ResultI.StrictCone
end
