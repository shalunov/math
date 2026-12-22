module
public import WeightedPhysicalVelocity16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 90000
open Set Filter Topology Matrix Algebra Cardinal
namespace EAC.ResultI.Weighted15.Leaf16
open Count.HP.Path.Relative Count.HP.Path.Forms StrictCone
variable {n k b:ℕ} {K:Type}[Field K][Algebra ℂ K] {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}
theorem framed_physical_bank (hq:Generic V q)(sf:Surface V)(st:Strict V)(A:Rows k n)(ai:Indep A)(sat:Sat A)
    (kp:0<k)(kn:k<n)(lo:AtLeast V (EAC.joint A) (k+1))(hi:¬AtLeast V (EAC.joint A) (k+2))
    (U:Rows (k+b) n)(rank:Indep U)(left:∀j,U (Fin.castAdd b j)=A j)
    {J:Type}[Countable J](cut:J→OldRing q A)(cn:∀i,cut i≠0):
    ∃B:DifferentialLeaf (OldRing q A),(∀i,B.η 0 (cut i)≠0) ∧
      ∃u:OldRing q A,Spread.IsFull (addRead q A) (mulRead q A) u ∧
      B.δ (B.coeff (fracIn u))=1 ∧
      (∀i,B.δ (B.coeff (fracIn (mulRead q A i)))=B.coeff (fracIn (mulRead q A i))*B.δ (B.coeff (fracIn (addRead q A i)))) ∧
      Clock.PhysicalBank B (fun j:Fin b=>rowSlot q A (U (Fin.natAdd k j))):=by
  obtain ⟨η,hol,gn,mov,inj,nz,log⟩:=original_old_leaf hq sf st A ai sat kp kn lo hi cut cn
  let φ:=arcHom η hol
  obtain ⟨L,e,eq,read⟩:=func_field_model φ inj
  let g(c:OldRing q A):L:=e (algebraMap _ _ c)
  have read(c:OldRing q A):((g c):Mero.M)=φ c:=read c
  have degree:trdeg ℂ L=(k+1:ℕ):=eq.trans (old_degree hq sf.1.1 A lo hi)
  let x(i):=g (addRead q A i)
  let y(i):=g (mulRead q A i)
  have logg(i):Mero.D ((y i:L):Mero.M)=(y i:Mero.M)*Mero.D ((x i:L):Mero.M):=by simp only [x,y,read];exact log i
  have non(i):(y i:Mero.M)≠0:=by change (g (mulRead q A i):Mero.M)≠0;rw [read];exact nz i
  have lin(r:Row k)(zero:Mero.D (∑i,(r i:Mero.M)*(x i:Mero.M))=0):r=0:=by
    apply rows_mod_constants hq sf A A ai φ inj r
    simpa only [x,read,addRead,rowSlot] using zero
  have li:=field_log_forms (I:=Unit) (fun _=>Mero.D) (fun z=>by simpa using Mero.constants_exact z)
    (fun i=>(x i:Mero.M)) (fun i=>(y i:Mero.M)) non (fun _=>logg) (fun r h=>lin r (h ()))
  obtain ⟨c,cm⟩:=mov
  have un:Mero.D (g c:Mero.M)≠0:=by rw [read];exact arc_moves η hol c cm
  have inside:=normalized_derivatives L degree x y li
    (fun i=>by change Mero.D (y i:Mero.M)/(y i:Mero.M)-Mero.D (x i:Mero.M)=0;rw [logg,mul_div_cancel_left₀ _ (non i),sub_self]) (g c) un
  obtain ⟨δ,compat⟩:=rational_speed L (g c) un inside
  let B:DifferentialLeaf (OldRing q A):=⟨η,hol,L,e,read,δ,_,inv_ne_zero un,compat⟩
  have fr:Spread.IsFull (addRead q A) (mulRead q A) c:=by
    unfold Spread.IsFull;rw [Spread.map_frame]
    let φ₀:=L.val.comp e.toAlgHom
    apply Spread.frame_total _ _ (Spread.regular_frame_independent φ₀ _ _ _ _ li Mero.D logg un) (e.trdeg_eq.trans degree)
    intro i h;apply non i
    change φ₀ (Spread.incR (mulRead q A i))=0
    exact (congrArg φ₀ h).trans (map_zero φ₀)
  have unitδ:δ (g c)=1:=by
    apply Subtype.ext;change (δ (g c):Mero.M)=1
    rw [←compat,inv_mul_cancel₀ un]
  have logs(i):δ (y i)=y i*δ (x i):=by
    apply Subtype.ext
    change (δ (y i):Mero.M)=(y i:Mero.M)*(δ (x i):Mero.M)
    rw [←compat,←compat,logg];ring
  refine ⟨B,gn,c,fr,unitδ,logs,Clock.physical_bank B _ (Clock.bank_with_jets B _ ?_)⟩
  let future(j:Fin b):=arcExp η hol (rowSlot q A (U (Fin.natAdd k j)))
  let w(j):=φ (rowSlot q A (U j))
  have ind:=rows_mod_constants hq sf A U rank φ inj
  let j:Fin (k+b):=⟨0,by omega⟩
  have ne:Mero.D (w j)≠0:=by
    intro zero
    have z:=ind (Pi.single j 1) (by simpa [Pi.single_apply,ite_mul,Finset.sum_ite_eq',w] using zero)
    have bad:=congrFun z j;simp at bad
  apply true_leaf_exponentials L (by simpa only [Nat.cast_add,Nat.cast_one] using degree.le) w (φ∘mulRead q A) future
    (fun i=>by change φ (rowSlot q A (U i))∈L;rw [←read];exact (g _).property) (fun i=>by change φ (mulRead q A i)∈L;rw [←read];exact (g _).property) _ _ ind j ne
  · exact Fin.addCases (fun i=>by rw [Fin.append_left];exact nz i) (fun j=>by rw [Fin.append_right];exact arcExp_ne η hol _)
  · exact Fin.addCases (fun i=>by rw [Fin.append_left];change _=_*Mero.D (φ (rowSlot q A (U _)));rw [left];exact log i)
      (fun j=>by rw [Fin.append_right];exact arcExp_diff η hol _)
end EAC.ResultI.Weighted15.Leaf16
end
