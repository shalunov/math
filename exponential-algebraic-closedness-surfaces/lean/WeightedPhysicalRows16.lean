module
public import WeightedPhysicalArcReads16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra AddMonoidAlgebra Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.Spread
open Count.HP.Path.Relative.Slab Clock Wronskian16 StrictCone
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{b:ℕ}
namespace OldArc
variable {k:ℕ}{x y:Fin k→R}(B:DifferentialLeaf R){F:Type}[Field F][Algebra F (T B.L)]
def value (P:LaurentRing (T B.L) b){N:ℕ}(J:Fin N≃↥P.coeff.support)(z:Fin b→R)(p:OldArc x y)(w:ℂ):ℂ:=
  ∑j,p.scalar (displayTime B (P.coeff (J j).val)) w*Complex.exp (p.η w (weightArg z (J j).val))
def rowGerm (P:LaurentRing (T B.L) b){N:ℕ}(J:Fin N≃↥P.coeff.support)(z:Fin b→R)(p:OldArc x y):Mero.M:=
  ∑j,(displayTime B (P.coeff (J j).val)).read p.readM*arcExp p.η p.hol (weightArg z (J j).val)
theorem row_germ (P:LaurentRing (T B.L) b){N:ℕ}(J:Fin N≃↥P.coeff.support)(z:Fin b→R)(p:OldArc x y):
    (rowGerm B P J z p).val=Mero.raw (value B P J z p):=by
  change Mero.ringAt.subtype (∑j,_)=_;rw [map_sum]
  have eq(j):Mero.ringAt.subtype ((displayTime B (P.coeff (J j).val)).read p.readM*arcExp p.η p.hol (weightArg z (J j).val))=
    Mero.raw (fun w=>p.scalar (displayTime B (P.coeff (J j).val)) w*Complex.exp (p.η w (weightArg z (J j).val))):=by
    change ((displayTime B _).read p.readM).val*(arcExp p.η p.hol _).val=_
    rw [p.scalar_read];rfl
  simp_rw [eq];change ∑j,(germRing (K:=ℂ) (fun w=>p.scalar (displayTime B (P.coeff (J j).val)) w*Complex.exp (p.η w (weightArg z (J j).val))))=_
  rw [←map_sum];apply Mero.eq_germ.mpr;exact .of_forall (fun w=>Finset.sum_apply ..)

theorem actual_rows (u:R)(full:IsFull x y u)(unit:B.δ (embedOld B u)=1)
    (lgen:∀j,B.δ (embedOld B (y j))=embedOld B (y j)*B.δ (embedOld B (x j)))
    (δ:Derivation F (T B.L) (T B.L))(rd:∀p:B.L[X],δ (inc p)=inc (pder B.δ p))(W:R[X])
    (z:Fin b→R)(P:LaurentRing (T B.L) b){N:ℕ}(J:Fin N≃↥P.coeff.support):
    ∃cut:R[X],cut≠0 ∧∀p:OldArc x y,p.readC cut≠0→Mero.D (p.readM W)=1→
      (fun j=>arcExp p.η p.hol (weightArg z (J j).val)) ᵥ*
        readMat OldArc.readM (displayTime B) p (entry B z δ P J)=
      (fun l:Fin N=>Mero.D^[l.val] (rowGerm B P J z p)) ᵥ*
        readMat OldArc.readM (displayTime B) p (fun l k:Fin N=>convertJet δ (embedTime B W) k.val l.val):=by
  classical
  let φ(p:OldArc x y):=arcHom p.η p.hol
  let σ:OldArc x y→R[X]→+*Mero.M:=atSlice φ OldArc.clock
  let D:OldArc x y→Derivation ℂ Mero.M Mero.M:=fun _=>Mero.D
  let vel:=speedAt φ D u
  let Q:=displayTime B
  have all(v):CorrectAt σ Q δ D vel v:=all_spatial_derivatives B x y u full unit lgen δ rd φ OldArc.clock D OldArc.log v
  let w:=embedTime B W
  let γ(j:Fin N):=P.coeff (J j).val
  let r(j:Fin N):=arg B z (J j).val
  let Y(j:Fin N)(p:OldArc x y):=arcExp p.η p.hol (weightArg z (J j).val)
  have lg(j):∀ᶠp in goodFilter σ,D p (Y j p)=Y j p*D p (spec σ Q p (r j)):=by
    filter_upwards [spec_old B φ OldArc.clock (weightArg z (J j).val)] with p hp
    change spec σ Q p (r j)=_ at hp;rw [hp];exact arcExp_diff .. 
  have rows:=moving_rows σ Q (embedTime_inj B) δ D vel all w γ r Y lg
  obtain ⟨c,ne,cut⟩:=(cut_iff σ).mp (rows.and (spec_reg σ Q (embedTime_inj B) W))
  refine ⟨c,ne,?_⟩;intro p guard free
  obtain ⟨e,act⟩:=cut p (p.nz_germ c guard)
  apply e;change Mero.D (spec σ Q p (embedTime B W))=1;rw [act];exact free
end OldArc
end EAC.ResultI.Weighted15.Leaf16.Spread
end
