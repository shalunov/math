module
public import StrictProjectedToricSlice16
@[expose] public section
noncomputable section
open Set Filter Topology Matrix
open scoped Classical
namespace EAC.ResultI.StrictCone.Freeze15.Rows
open FlatSlice16
variable {n d:ℕ} {X:Vec (d+1)→Vec n} {x:Vec (d+1)}

def FullBlock.remEnum (B:FullBlock X x):Fin (n-B.h)≃↥(B.Iᶜ:Set (Fin n)):=by
  have e:=Fintype.card_congr B.enum
  have c:Fintype.card (B.Iᶜ: Set (Fin n))=n-B.h:=by
    simp only [Fintype.card_fin] at e
    rw [Fintype.card_compl_set,Fintype.card_fin,←e]
  exact (Fintype.equivFinOfCardEq c).symm
def FullBlock.remRows (B:FullBlock X x):Rows (n-B.h) n:=fun i=>B.U (B.remEnum i).val
def FullBlock.remLift (B:FullBlock X x):Rows n (n-B.h):=fun i j=>B.D i (B.remEnum j).val
def FullBlock.baseLift (B:FullBlock X x):Rows n B.h:=fun i j=>B.D i (B.enum j).val

theorem FullBlock.block_matrix (B:FullBlock X x):
    B.remRows*B.remLift=1 ∧ B.baseLift*B.L+B.remLift*B.remRows=1 ∧ B.L*B.remLift=0:=by
  classical
  have ud (a b:Fin n):∑j,B.U a j*B.D j b=(1:Rows n n) a b:=congrFun (congrFun B.left a) b
  refine ⟨?_,?_,?_⟩
  · ext i j
    change ∑k,B.U (B.remEnum i).val k*B.D k (B.remEnum j).val=_
    rw [ud];by_cases ij:i=j
    · subst j;simp
    have ne:(B.remEnum i).val≠(B.remEnum j).val:=fun eq=>ij (B.remEnum.injective (Subtype.ext eq))
    simp [Matrix.one_apply_ne ne,Matrix.one_apply_ne ij]
  · ext i j
    let f:=fun k:Fin n=>B.D i k*B.U k j
    have sumB:∑k:Fin B.h,f (B.enum k).val=∑k:B.I,f k.val:=B.enum.sum_comp (fun k:B.I=>f k.val)
    have sumR:∑k:Fin (n-B.h),f (B.remEnum k).val=∑k:(B.Iᶜ:Set (Fin n)),f k.val:=B.remEnum.sum_comp (fun k:(B.Iᶜ:Set (Fin n))=>f k.val)
    change (∑k,f (B.enum k).val)+(∑k,f (B.remEnum k).val)=_
    rw [sumB,sumR]
    exact (Fintype.sum_subtype_add_sum_subtype (·∈B.I) f).trans (congrFun (congrFun B.right i) j)
  · ext i j;change (∑k,B.U (B.enum i).val k*B.D k (B.remEnum j).val)=0
    rw [ud,Matrix.one_apply_ne];exact fun eq=>(B.remEnum j).property (eq ▸ (B.enum i).property)

theorem FullBlock.toric_recover (B:FullBlock X x) (y:Vec n) (yt:Torus y):
    monMap B.baseLift (monMap B.L y)*monMap B.remLift (monMap B.remRows y)=y:=by
  rw [←mon_comp _ _ yt,←mon_comp _ _ yt,←mon_plus _ _ yt,B.block_matrix.2.1,mon_one]

theorem FullBlock.real_recover (B:FullBlock X x) (w:WeightCone n):
    realRows B.baseLift (realRows B.L w)+realRows B.remLift (realRows B.remRows w)=w:=by
  rw [←rows_comp,←rows_comp]
  calc _=realRows (B.baseLift*B.L+B.remLift*B.remRows) w:=by
        ext i;simp [realRows_coord,wt,Int.cast_add,add_mul,Finset.sum_add_distrib]
       _=w:=by rw [B.block_matrix.2.1,rows_one]

theorem FullBlock.remaining_equiv (B:FullBlock X x):
    ∃e:(realRows B.L).ker≃L[ℝ]WeightCone (n-B.h),
      (∀v,e v=realRows B.remRows v.val) ∧ ∀u,(e.symm u).val=realRows B.remLift u:=by
  let G:=(realRows B.remRows).comp (realRows B.L).ker.subtype
  have right (q:WeightCone (n-B.h)):realRows B.remRows (realRows B.remLift q)=q:=by
    rw [←rows_comp,B.block_matrix.1,rows_one]
  have mem (q:WeightCone (n-B.h)):realRows B.remLift q∈(realRows B.L).ker:=by
    change realRows B.L (realRows B.remLift q)=_;rw [←rows_comp,B.block_matrix.2.2]
    ext i;simp [realRows_coord,wt]
  let J:= (realRows B.remLift).codRestrict (realRows B.L).ker mem
  have left (v:(realRows B.L).ker):J (G v)=v:=by
    apply Subtype.ext
    change realRows B.remLift (realRows B.remRows v.val)=v.val
    simpa only [show realRows B.L v.val=0 from v.property,map_zero,zero_add] using B.real_recover v.val
  let e:=LinearEquiv.ofBijective G ⟨Function.LeftInverse.injective left,Function.RightInverse.surjective (f:=G) (g:=J) right⟩
  refine ⟨e.toContinuousLinearEquiv,fun _=>rfl,fun u=>?_⟩
  have eq:e.symm u=J u:=e.injective ((e.apply_symm_apply u).trans (right u).symm)
  exact congrArg Subtype.val eq

/-- Drop precisely the already imposed bounded rows. The reduced physical
variety is closed and irreducible, and each of its complex points lifts to
the original H-slice with named, unchanged character values. -/
theorem FullBlock.drop_frozen {Z:Set (Point n)} (B:FullBlock X x)
    (hc:ClosedG Z) (ir:Irred Z) (a:Vec n) (u:Vec B.h)
    (ac:∀p∈Z,p.1=a) (fix:∀p∈Z,monMap B.L p.2=u):
    ClosedG (imageClosure Z B.remRows) ∧ Irred (imageClosure Z B.remRows) ∧
      (∀y∈imageClosure Z B.remRows,
        affineTor B.remLift a (monMap B.baseLift u) y∈Z) ∧
      Trop (imageClosure Z B.remRows)=(realRows B.remRows) '' Trop Z:=by
  obtain ⟨p,hp⟩:=ir.1
  have ut:Torus u:=fix p hp ▸ mon_torus B.L (hc.1 _ hp)
  apply projected_slice _ _ B.block_matrix.1 _ _ (mon_torus _ ut) hc ir
  intro y hy;apply Prod.ext (ac y hy).symm
  change monMap B.baseLift u*monMap B.remLift (monMap B.remRows y.2)=_
  rw [←fix y hy];exact B.toric_recover _ (hc.1 _ hy)
end EAC.ResultI.StrictCone.Freeze15.Rows
end
