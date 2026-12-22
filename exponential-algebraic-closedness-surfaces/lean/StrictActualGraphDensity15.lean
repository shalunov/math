module
public import StrictDenseEnlarged15
@[expose] public section
noncomputable section
open Set Filter Topology Module MvPolynomial Algebra Cardinal
namespace EAC.ResultI.StrictCone.Freeze15.Hol
open Return14
variable {a d h:ℕ} (p:Vec d) (S:Set (Vec a)) (X:Vec d→Vec a)
variable (ax:∀i,AnalyticAt ℂ (fun b=>X b i) p) (inside:∀ᶠ b in 𝓝 p,X b∈S)
theorem evaluates (P:MvPolynomial (Fin a) ℂ):∃v:AnalyticAt ℂ (fun b=>eval (X b) P) p,
    ofHol p _ v=aeval (fun i=>ofHol p (fun b=>X b i) (ax i)) P:=eval_germ p (fun i b=>X b i) ax P
def pointMap:CoordRing S→ₐ[ℂ]M p:=Ideal.Quotient.liftₐ (coordIdeal S) (aeval (fun i=>ofHol p (fun b=>X b i) (ax i))) (by
  intro P vanish
  obtain ⟨v,e⟩:=evaluates p X ax P
  rw [←e,←map_zero (algebraMap (R p) (M p))]
  apply (eq_ofHol p (g:=fun _=>0) (ag:=analyticAt_const)).mpr
  filter_upwards [inside] with b hb;exact vanish (X b) hb)
theorem pointMap_eq (P:MvPolynomial (Fin a) ℂ):pointMap p S X ax inside (Ideal.Quotient.mk _ P)=
    ofHol p _ (evaluates p X ax P).choose:=(evaluates p X ax P).choose_spec.symm

theorem nested_eval (Y:Fin h→Vec d→ℂ) (ay:∀i,AnalyticAt ℂ (Y i) p)
    (P:MvPolynomial (Fin h) (MvPolynomial (Fin a) ℂ)):
    ∃v:AnalyticAt ℂ (fun b=>eval₂ (eval (X b)) (fun i=>Y i b) P) p, ofHol p _ v =
      eval₂ (aeval (fun i=>ofHol p (fun b=>X b i) (ax i))).toRingHom (fun j=>ofHol p (Y j) (ay j)) P:=by
  induction P using MvPolynomial.induction_on with
  | C c=>simp only [eval₂_C];exact evaluates p X ax c
  | add P Q hp hq=>
    obtain ⟨ap,ep⟩:=hp;obtain ⟨aq,eq⟩:=hq
    simp only [eval₂_add];exact ⟨ap.fun_add aq,(ofHol_add p ap aq).trans (congrArg₂ (·+·) ep eq)⟩
  | mul_X P j hp=>
    obtain ⟨v,e⟩:=hp
    simp only [eval₂_mul,eval₂_X];exact ⟨v.fun_mul (ay j),(ofHol_mul p v (ay j)).trans (congrArg (·*ofHol p _ (ay j)) e)⟩

include ax inside
/-- In an actual neighbourhood of any fixed nonzero scale, the graph of
the selected exponentials is Zariski dense in S × affine h-space, hence
also in the full enlarged torus base. No prior dominance assumption on
the parameterization X, nor any differential geometry witness. -/
theorem graph_dense (prime:ClosedPrime S) (upper:¬AtLeast S id (d+1))
    (q:Fin d→MvPolynomial (Fin a) ℂ)
    (recover:∀i,(fun b=>eval (X b) (q i))=ᶠ[𝓝 p](fun b=>b i))
    (Z:Fin h→MvPolynomial (Fin a) ℂ)
    (free:∀r:Row h,r≠0→∀c:ℂ,∃s∈S,(∑i,r i • eval s (Z i))≠c)
    (P:MvPolynomial (Fin h) (MvPolynomial (Fin a) ℂ))
    (vanish:∀ᶠ b in 𝓝 p,eval₂ (eval (X b)) (fun i=>Complex.exp (eval (X b) (Z i))) P=0):
    ∀s∈S,∀y:Vec h,eval₂ (eval s) y P=0:=by
  letI : (coordIdeal S).IsPrime:=coordPrime S prime
  letI : Algebra.FiniteType ℂ (CoordRing S):=Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ (coordIdeal S)) (Ideal.Quotient.mkₐ_surjective ℂ _)
  let π:=Ideal.Quotient.mk (coordIdeal S)
  let σ:=pointMap p S X ax inside
  let f (i:Fin h) (b:Vec d):=eval (X b) (Z i)
  have af (i:Fin h):AnalyticAt ℂ (f i) p:=(evaluates p X ax (Z i)).choose
  have free' (r:Row h) (nr:r≠0) (c:ℂ):(∑i,r i • π (Z i))≠algebraMap ℂ (CoordRing S) c:=by
    intro e;obtain ⟨s,mem,bad⟩:=free r nr c
    apply bad
    have eq:=congrArg (atPoint S s mem) e
    simpa [atPoint,π,aeval_eq_eval] using eq
  have sep:=dense_enlarged p σ (π ∘ q) (fun i=>(pointMap_eq p S X ax inside (q i)).trans ((eq_ofHol p).mpr (recover i)))
    (coordinate_degree S prime upper) (π ∘ Z) f af (fun i=>pointMap_eq p S X ax inside (Z i)) free'
  let y (i:Fin h):=ofHol p (fun b=>Complex.exp (f i b)) (af i).cexp
  have e: eval₂ (aeval (fun i=>ofHol p (fun b=>X b i) (ax i))).toRingHom y P=0:=by
    obtain ⟨v,e⟩:=nested_eval p X ax (fun i b=>Complex.exp (f i b)) (fun i=>(af i).cexp) P
    exact e.symm.trans (((eq_ofHol p (g:=fun _=>0) (ag:=analyticAt_const)).mpr vanish).trans (map_zero (algebraMap (R p) (M p))))
  have P0:map π P=0:=sep _ (by rw [eval₂_map];exact e)
  intro s hs u
  have z:=congrArg (eval₂Hom (atPoint S s hs).toRingHom u) P0
  have same:(atPoint S s hs).toRingHom.comp π=eval s:=by
    apply RingHom.ext;intro Q;change aeval s Q=eval s Q;rw [aeval_eq_eval]
  simpa only [map_zero,coe_eval₂Hom,eval₂_map,same] using z

end EAC.ResultI.StrictCone.Freeze15.Hol
end
