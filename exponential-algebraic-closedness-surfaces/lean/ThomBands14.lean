module
public import ScalarBands14
public import HorizontalCapture14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open Uniform.Capture14 Path.RealSigns EAC.ResultI.Count.HP.Uniform Uniform.SurfaceCount Uniform.SurfaceSigns Geo
variable {S I : Type} {n : ℕ}
def BandBranch (L : Finset (Equation I n)) := Bool ⊕ (Σp:L,Fin (p.val.natDegree+1)→Fin 3)
instance (L : Finset (Equation I n)) : Fintype (BandBranch L) := by unfold BandBranch;infer_instance
def endValue (s : Bool) : ℝ := if s then 1 else -1
def BranchRow {L : Finset (Equation I n)} : BandBranch L → (I→ℝ)→Space n→ℝ→Prop
  | .inl s,_,_,y => y=endValue s
  | .inr ⟨q,tag⟩,x,v,y=>FiberRule (fun _=>univ) q.val tag x v y
def bfun {L : Finset (Equation I n)} : BandBranch L → (I→ℝ)→Space n→ℝ
  | .inl s,_,_=>endValue s
  | .inr ⟨q,tag⟩,x,v=>height (fun _=>univ) q.val tag x v
theorem bfun_eq {L : Finset (Equation I n)} (j : BandBranch L) {x v y} (h : BranchRow j x v y) :
    bfun j x v=y := by
  rcases j with j|⟨q,tag⟩
  · exact h.symm
  exact height_eq h
theorem bfun_cont {L : Finset (Equation I n)} (j : BandBranch L) (x) {D:Set (Space n)}
    (h : ∀v∈D,∃y,BranchRow j x v y) : ContinuousOn (bfun j x) D := by
  rcases j with j|⟨q,tag⟩
  · exact continuousOn_const
  exact (height_cont _ _ _ x).mono h
theorem branch_form {L : Finset (Equation I n)} (j : BandBranch L)
    {U : Set (α→ℂ)} {x : α→I→ℝ} {v:α→Space n} {y:α→ℝ}
    (hx : V false U x) (hv : V false U v) (hy : T false U y) :
    Form false U (fun a=>BranchRow j (x a) (v a) (y a)) := by
  rcases j with j|⟨q,tag⟩
  · exact Uniform.eq hy (Uniform.c _)
  have un : Format false (fun (_:I→ℝ)=> (univ:Set (Space (n+1)))) := by
    apply (Uniform.eq (Uniform.c 0) (Uniform.c 0)).congr;intro a;simp
  exact fibre_rule_form un _ _ hx hv hy
def PairDomain {L : Finset (Equation I n)} (F : (I→ℝ)→Set (Space (n+1))) (j k : BandBranch L) (d : I→ℝ) :=
  {v | ∃ l u,BranchRow j d v l ∧ BranchRow k d v u ∧ ∀s,unit s→ Local.put ((1-s)*l+s*u) v∈F d}

theorem pair_form {L : Finset (Equation I n)} {F : (I→ℝ)→Set (Space (n+1))} (hf : Format false F)
    (j k : BandBranch L) : Format false (PairDomain F j k) := by
  let U := joint (parameters I) (vars n)
  have hx : V false U Prod.fst := fun i=>.var (.inl ⟨_,⟨i,rfl⟩,rfl⟩)
  have hv : V false U Prod.snd := fun i=>.var (.inr ⟨_,⟨i,rfl⟩,rfl⟩)
  apply Uniform.ex (fun (a : (I→ℝ)×Space n) l=>∃u, BranchRow j a.1 a.2 l ∧ BranchRow k a.1 a.2 u ∧ ∀s,unit s→Local.put ((1-s)*l+s*u) a.2∈F a.1)
  apply Uniform.ex
  refine (branch_form j (Uniform.wv (Uniform.wv hx)) (Uniform.wv (Uniform.wv hv)) (Uniform.w (Uniform.fresh false U))).conj
    ((branch_form k (Uniform.wv (Uniform.wv hx)) (Uniform.wv (Uniform.wv hv)) (Uniform.fresh false _)).conj ?_)
  apply Uniform.allR
  refine Uniform.imp (unit_form (Uniform.fresh false _)) (evalFormat hf (Uniform.wv (Uniform.wv (Uniform.wv hx))) (putTerms ?_ (Uniform.wv (Uniform.wv (Uniform.wv hv)))))
  exact Ruled.add_term (Ruled.mul_term (Uniform.sub (Uniform.c 1) (Uniform.fresh false _)) (Uniform.w (Uniform.w (Uniform.fresh false U))))
    (Ruled.mul_term (Uniform.fresh false _) (Uniform.w (Uniform.fresh false _)))

def swept {L : Finset (Equation I n)} (F : (I→ℝ)→Set (Space (n+1))) (j k : BandBranch L) (q : I→ℝ) (v : ℝ→Space n) :=
  {y | ∃t, v t∈PairDomain F j k q ∧ ∃s,unit s ∧ y=(1-s)*bfun j q (v t)+s*bfun k q (v t)}
theorem swept_boundary {A : Params (S×ℝ)} (H : ControlledRing A) {q : S→I→ℝ} {v : S→ℝ→Space n}
    (hq : ∀i,A.test (fun z : S×ℝ=>q z.1 i)) (hv : ∀i,A.test (fun z : S×ℝ=>v z.1 z.2 i))
    {F : (I→ℝ)→Set (Space (n+1))} (hf : Format false F)
    {L : Finset (Equation I n)} (j k : BandBranch L) :
    BoundaryFinite (fun z:S×ℝ=>z.2∈swept F j k (q z.1) (v z.1)) := by
  let D x := PairDomain F j k (q x)
  have hD := controlled_path H hq hv (pair_form hf j k)
  have hc (x:S) : Continuous (v x) := continuous_pi fun i=>(H _ (hv i)).1 x
  apply band_boundary hD (fun x t=>bfun j (q x) (v x t)) (fun x t=>bfun k (q x) (v x t)) _ _ (Ioo 0 1) isPreconnected_Ioo
  · intro x; have h : ContinuousOn (bfun j (q x)) (D x) := bfun_cont _ _ (by rintro w ⟨l,u,hl,hu,hh⟩;exact ⟨l,hl⟩)
    exact h.comp (hc x).continuousOn (fun _ h=>h)
  intro x; have h : ContinuousOn (bfun k (q x)) (D x) := bfun_cont _ _ (by rintro w ⟨l,u,hl,hu,hh⟩;exact ⟨u,hu⟩)
  exact h.comp (hc x).continuousOn (fun _ h=>h)
theorem swept_sub {L : Finset (Equation I n)} (F : (I→ℝ)→Set (Space (n+1))) (j k : BandBranch L) (q : I→ℝ) (v : ℝ→Space n) :
    swept F j k q v ⊆ shadow F q v := by
  rintro y ⟨t,⟨l,u,hl,hu,H⟩,s,hs,ey⟩
  rw [bfun_eq j hl,bfun_eq k hu] at ey
  exact ⟨t,ey ▸ H s hs⟩
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
