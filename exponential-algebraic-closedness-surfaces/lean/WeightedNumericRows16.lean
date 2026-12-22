module
public import WeightedHolomorphicJetValues16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra AddMonoidAlgebra Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.Spread
open Count.HP.Path.Relative.Slab Clock Wronskian16 StrictCone
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{b:ℕ}
namespace OldArc
variable {k:ℕ}{x y:Fin k→R}(B:DifferentialLeaf R){F:Type}[Field F][Algebra F (T B.L)]
theorem numeric_rows (u:R)(full:IsFull x y u)(unit:B.δ (embedOld B u)=1)
    (lgen:∀j,B.δ (embedOld B (y j))=embedOld B (y j)*B.δ (embedOld B (x j)))
    (δ:Derivation F (T B.L) (T B.L))(rd:∀p:B.L[X],δ (inc p)=inc (pder B.δ p))(W:R[X])
    (z:Fin b→R)(P:LaurentRing (T B.L) b){N:ℕ}(J:Fin N≃↥P.coeff.support)
    (nz:(entry B z δ P J).det≠0):
    ∃cut:R[X],cut≠0 ∧∀p:OldArc x y,p.readC cut≠0→Mero.D (p.readM W)=1→
      let A:=entry B z δ P J
      let T:Matrix (Fin N) (Fin N) (Clock.T B.L):=fun l k=>convertJet δ (embedTime B W) k.val l.val
      let Q:=displayTime B
      let U:=readMat OldArc.readC Q p A
      U.det≠0 ∧ U⁻¹=readMat OldArc.readC Q p A⁻¹ ∧ AnalyticAt ℂ (value B P J z p) 0 ∧
      (fun j=>Complex.exp (p.η 0 (weightArg z (J j).val))) ᵥ* U=
        (fun l:Fin N=>iteratedDeriv l.val (value B P J z p) 0) ᵥ* readMat OldArc.readC Q p T:=by
  classical
  let Q:=displayTime B
  let σ:OldArc x y→R[X]→+*ℂ:=OldArc.readC
  let A:=entry B z δ P J
  let T:Matrix (Fin N) (Fin N) (Clock.T B.L):=fun l k=>convertJet δ (embedTime B W) k.val l.val
  obtain ⟨cut,ne,rows⟩:=actual_rows B u full unit lgen δ rd W z P J
  have adm (A:Matrix (Fin N) (Fin N) (Clock.T B.L)):=Filter.eventually_all.mpr fun (i:Fin N)=>Filter.eventually_all.mpr fun (j:Fin N)=>regular_read σ (Q (A i j))
  have coeff:=Filter.eventually_all.mpr fun j:Fin N=>regular_read σ (Q (P.coeff (J j).val))
  apply (cut_iff σ).mp
  filter_upwards [regular_cut σ cut ne,finite_inverse σ Q (embedTime_inj B) A nz,adm A,adm T,coeff] with p guard inv ha ht hc free
  have af:=p.val_hol B P J z hc
  refine ⟨inv.1,inv.2,af,?_⟩
  have eq:=rows p guard free
  ext l
  have a(j):HasAt (arcExp p.η p.hol (weightArg z (J j).val)) (Complex.exp (p.η 0 (weightArg z (J j).val))):=
    ⟨_,(p.hol _).cexp,rfl,rfl⟩
  have b(j:Fin N):HasAt (Mero.D^[j.val] (rowGerm B P J z p)) (iteratedDeriv j.val (value B P J z p) 0):=
    HasAt.jets af (row_germ B P J z p) _
  have left:=HasAt.sum Finset.univ _ _ (fun (j:Fin N) _=>(a j).mul (p.scalar_at (Q (A j l)) (ha j l)))
  have right:=HasAt.sum Finset.univ _ _ (fun (j:Fin N) _=>(b j).mul (p.scalar_at (Q (T j l)) (ht j l)))
  have e:=congrFun eq l
  change (∑j,arcExp _ _ _*(Q (A j l)).read p.readM)=∑j,Mero.D^[j.val] (rowGerm B P J z p)*(Q (T j l)).read p.readM at e
  rw [e] at left;exact left.unique right
end OldArc
end EAC.ResultI.Weighted15.Leaf16.Spread
end
