import IU1712Choice
/-! Reading the empty and full choices. All minima quantify over the actual
families of the extension. We also exhibit the names and the forcing test. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
universe u
namespace IU1712.Pairing
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
open MixedBV.Ground.Relative.Native Signed Fusion
variable {M N D L V S T E J a r s t : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

def Powers (N D V r : ZFSet.{u}) :=
  (¬ RangeAt D V r → GCHAt N r) ∧
  (RangeAt D V r → ∃ s ∈ N, ∃ t ∈ N, Next N r s ∧ Next N s t ∧ PowerSize N r t)

theorem powers (h : InfinitePart N D V J r {∅}) : Powers N D V r := by
  obtain ⟨s,sm,rs,h,j,_⟩ := h
  refine ⟨fun n => ⟨_,sm,rs,j n⟩,?_⟩
  intro a
  obtain ⟨t,tm,st,b⟩ := h a
  exact ⟨_,sm,_,tm,rs,st,b⟩

theorem cofinal_failures (W : Space N) (lm : L ∈ N) (scale : Scale N D L V)
    (inf : ¬ FiniteOrdinal D)
    (pr : ∀ r ∈ N, Relative.Infinite N r → Powers N D V r) :
    ∀ x ∈ L, ∃ r ∈ L, x ∈ r ∧ Relative.Infinite N r ∧ ¬ GCHAt N r := by
  apply Stock.cofinalBreaks W scale inf
  intro x xl h
  obtain ⟨i,hi,p⟩ := h
  obtain ⟨dx,k⟩ := scale.1.2.1 _ hi _ xl p
  have ix : Relative.Infinite N x := ⟨k.1, fun f => inf
    ⟨k.1.1.sub dx,f.2.2 _ dx,fun _ u => f.2.2 _ (k.1.1.1 _ dx _ u)⟩⟩
  exact (pr x (W.down lm xl) ix).2 ⟨_,hi,p⟩

theorem none_selected (dl : D ∈ L) (j : Table N D L V ∅ T E J) :
    ¬ CofSelected J L := by
  intro cf
  obtain ⟨t,_,tj,_⟩ := cf D dl
  obtain ⟨i,_,e,_⟩ := (j.selected.2 t).mp tj
  exact notMem_empty i e

theorem all_selected (scale : Scale N D L V) (j : Table N D L V D T E J) :
    CofSelected J L := by
  intro x xl
  obtain ⟨i,hi,r,rl,p,xr⟩ := scale.1.2.2 x xl
  obtain ⟨s,q,_⟩ := j.tau.2.1.2 _ hi
  have sl := (pair_mem_prod.mp (j.tau.2.1.1 q)).2
  have rs := (j.tau.2.2 _ hi _ rl p _ sl).mp q
  exact ⟨_,sl,(j.selected.2 _).mpr ⟨_,hi,hi,q⟩,rs.2.1.1.1 _ rs.1 _ xr⟩

/-- Alongside the intrinsic minimum, the ground names of both ordinals
support a winning family name, the lower bound over all names, and
a forcing condition in this very filter. -/
def NamedMinimum (B : GroundZF M) (P : InternalForcing M) (G : Set P.Conditions)
    (k : Kind) (L t : ZFSet.{u}) :=
  Minimum (extension P G) k L t ∧
  ∃ lm : L ∈ M, ∃ tm : t ∈ M,
    CodedMinimum B G k (Code.old B P lm) (Code.old B P tm) ∧
    Hit B P G lm tm (minCode (ground_space P B) k)

theorem name_minimum (B : GroundZF M) (gen : Generic P G) (lm : L ∈ M) (tm : t ∈ M)
    {k : Kind} (m : Minimum (extension P G) k L t) : NamedMinimum B P G k L t := by
  have q : Minimum (extension P G) k ((Code.old B P lm).get G) ((Code.old B P tm).get G) := by
    rw [Code.old_get B lm gen,Code.old_get B tm gen]
    exact m
  exact ⟨m,lm,tm,(coded_minimum B gen _ _ _).mp q,(forced_minimum B gen _ _ _).mp q⟩

/-- The common spectrum at L and both low-degree and diameter-three tests
with their assigned size v. -/
structure Reading (N L s v : ZFSet.{u}) : Prop where
  successor : Next N L s
  strongLimit : StrongLimit N L
  sch : PowerSize N L s
  ordinary : Minimum N .ordinary L {∅}
  forest : Minimum N .forest L {∅}
  valency : Minimum N .valency L v
  bipartite : Minimum N .bipartite L v

theorem continued (nf : ¬ Fixed N L) (e : ¬ CofSelected J L)
    (p : SingularPart N J L {∅}) : ∃ s ∈ N, Reading N L s {∅} := by
  obtain ⟨s,sm,k,h,p,u,_,low,_,forest⟩ := p
  have m := low (fun w => w.elim nf e)
  exact ⟨_,sm,k,h,p,u,forest nf,m.2,m.1⟩

theorem stopped (nf : ¬ Fixed N L) (c : CofSelected J L)
    (p : SingularPart N J L {∅}) : ∃ s ∈ N, Reading N L s s := by
  obtain ⟨s,sm,k,h,p,u,high,_,_,forest⟩ := p
  have m := high (.inr c)
  exact ⟨_,sm,k,h,p,u,forest nf,m.2,m.1⟩

theorem no_singleton (W : Space N) (sm : s ∈ N) (next : Next N L s)
    (one : ({∅} : ZFSet.{u}) ∈ L) {k : Kind} (m : Minimum N k L s) :
    ¬ Minimum N k L {∅} := by
  rintro ⟨⟨I,im,F,fm,⟨e,em,inj,_⟩,c⟩,_⟩
  have lt := next.2.1.1.1 _ next.1 _ one
  exact next.2.1.2 _ lt (compose_injections W sm im (W.down sm lt)
    (m.2 _ im _ fm c) ⟨_,em,inj⟩)

end IU1712.Pairing
end
