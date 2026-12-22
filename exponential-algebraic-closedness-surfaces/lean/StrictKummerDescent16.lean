module
public import StrictPolyMonodromy16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open scoped Classical
namespace EAC.ResultI.Toric16.Kummer
open Branch
variable {d:ℕ}

def qexp : C(LogDomain d,↥(punctured d)):=⟨fun v=>⟨sheetExp v,sheetExp_punctured v⟩,
  sheetExp.continuous.subtype_mk _⟩
def qlog (z:↥(punctured d)): LogDomain d:=fun i=>⟨log (z.val i),by
  change exp (log (z.val i))∈ball 0 1;rw [exp_log (z.2 i).2];exact (z.2 i).1⟩
theorem qexp_log (z:↥(punctured d)):qexp (qlog z)=z:=Subtype.ext (funext fun i=>exp_log (z.2 i).2)
theorem quotient_exp : IsQuotientMap (qexp (d:=d)) := by
  have op:IsOpenMap (sheetExp (d:=d)):=.piMap (f:=fun _:Fin d=>(exp ∘ (Subtype.val : H 1→ℂ)))
    (fun _=>Complex.isOpenMap_exp.comp (open_H 1).isOpenEmbedding_subtypeVal.isOpenMap) (by simp)
  exact (op.subtype_mk sheetExp_punctured).isQuotientMap qexp.continuous (fun z=>⟨_,qexp_log z⟩)

def dilate {m:ℕ} (hm:0<m) : C(LogDomain d,LogDomain d):=⟨fun v i=>⟨(m:ℂ)*(v i).val,by
  change exp _ ∈ball 0 1
  rw [exp_nat_mul,mem_ball_zero_iff,norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp (v i).2) hm.ne'⟩,
  continuous_pi fun i=>(continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).subtype_mk _⟩

variable {E:Type*} [TopologicalSpace E] (p:E→Vec d)
theorem factor_power {m:ℕ} (hm:0<m) (L:Sheet p)
    (period:∀k v,L.val (translate (m • k) v)=L.val v):
    ∃F:C(↥(punctured d),E),(∀v,F (qexp v)=L.val (dilate hm v)) ∧
      ∀z,p (F z)=fun i=>(z.val i)^m := by
  have ind {v y:LogDomain d} (eq:qexp v=qexp y):
      L.val (dilate hm v)=L.val (dilate hm y):=by
    have ee:=congrArg Subtype.val eq
    choose k rel using fun i=>exp_eq_exp_iff_exists_int.mp (show exp (v i).val=exp (y i).val from congrFun ee i)
    have e:dilate hm v=translate (m • k) (dilate hm y):=by
      funext i;apply Subtype.ext
      change (m:ℂ)*(v i).val=(m:ℂ)*(y i).val+((m • k i:ℤ):ℂ)*τ
      rw [rel i,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast];push_cast;unfold τ;ring
    rw [e,period]
  let F (z:↥(punctured d)):=L.val (dilate hm (qlog z))
  have comp: F∘qexp = L.val∘dilate hm := funext fun v=>ind (qexp_log (qexp v))
  have c:Continuous F:=quotient_exp.continuous_iff.mpr (comp ▸ L.val.continuous.comp (dilate hm).continuous)
  refine ⟨⟨F,c⟩,congrFun comp,?_⟩
  intro z;change p (L.val (dilate hm (qlog z)))=_
  rw [show p (L.val (dilate hm (qlog z)))=sheetExp (dilate hm (qlog z)) from congrFun L.property _]
  funext i;change exp ((m:ℂ)*log _)=_;rw [exp_nat_mul,exp_log (z.2 i).2]

/-- A single power splits the whole finite covering over the punctured
polydisc. The theorem lifts every actual point in every fibre, and asserts
global continuity of the sheets after simultaneous Kummer substitution. -/
theorem split_cover (cov:IsCoveringMapOn p (punctured d)) (v:LogDomain d)
    (fin:(p ⁻¹' {sheetExp v}).Finite):
    ∃m:ℕ,0<m ∧ ∀z:↥(punctured d),∀e:E,p e=(fun i=>z.val i^m) →
      ∃F:C(↥(punctured d),E),F z=e ∧ ∀x,p (F x)=fun i=>x.val i^m := by
  obtain ⟨m,hm,per⟩:=kill_deck p cov v fin
  refine ⟨m,hm,?_⟩;intro z e eq
  let u:=dilate hm (qlog z)
  have hu:p e=sheetExp u:=by rw [eq];funext i;change _=exp ((m:ℂ)*log _);rw [exp_nat_mul,exp_log (z.2 i).2]
  obtain ⟨L,⟨at0,over⟩,_⟩:=cov.existsUnique_continuousMap_lifts sheetExp hu sheetExp_punctured
  obtain ⟨F,h,proj⟩:=factor_power p hm ⟨L,over⟩ (per _)
  exact ⟨F,(qexp_log z) ▸ ((h (qlog z)).trans at0),proj⟩

end EAC.ResultI.Toric16.Kummer
end
