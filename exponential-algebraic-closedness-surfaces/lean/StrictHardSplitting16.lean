module
public import StrictStandardDensity16
public import StrictActualBalancedFan16
public import OrdinaryHardForm16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Module
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open EAC.Tropical Toric16.General16 Density
variable {d n e:ℕ} {W:Set (Point n)} {L:Layout W d}

def pieceBlade (B:Rows d n)(j:Branch d n)(l₀ l₁:Cut n)(X Y U V:Rate n):ℝ:=
  stripBlade B j l₀ l₁ X Y*stripBlade B j l₀ l₁ U V

theorem Catalogue.sum_occupied (C:Catalogue L)(F:Chamber C.walls × ↥L.jets→ℝ)
    (zero:∀s, C.occ s.1 s.2=0→F s=0): (∑s:Occupied C.occ,F s.val)=∑s,F s:=by
  classical
  let P:=fun s:Chamber C.walls × ↥L.jets=>0<C.occ s.1 s.2
  have eq:=Fintype.sum_subtype_add_sum_subtype P F
  have van:(∑s:{s//¬P s},F s.val)=0:=Finset.sum_eq_zero (fun s _=>zero _ (Nat.eq_zero_of_not_pos s.property))
  rw [van,add_zero] at eq;exact eq

theorem density_raw_on {B:Rate n→L[ℝ]Rate d}{Q:Rate n→L[ℝ]ℝ×ℝ}{S:Set (Rate d)} {τ:(ℝ×ℝ)→ℝ} {m ε:ℝ} {x:Rate n} (hx:B x∈S):
   Density.raw B Q S τ m ε x=(m/ε^2)*τ (ε⁻¹ • Q x):=if_pos hx

theorem Catalogue.split_regular (C:Catalogue L)(l₀ l₁:Cut n)(τ:(ℝ×ℝ)→ℝ)(X Y U V z:Rate n)(ε:ℝ)(rg:regular C.walls (realRows L.frame z)):
    hard C l₀ l₁ (fun y=>τ (ε⁻¹ • y)/ε^2) X Y U V z=
      ∑i:Occupied C.occ,
        Density.raw (realRows L.frame).toContinuousLinearMap (quotientMap L.frame i.val.2.val l₀ l₁) (patch C.walls i.val.1.val) τ
          (C.occ i.val.1 i.val.2) ε z * pieceBlade L.frame i.val.2.val l₀ l₁ X Y U V:=by
  let F:=fun s:Chamber C.walls × ↥L.jets=>
    Density.raw (realRows L.frame).toContinuousLinearMap (quotientMap L.frame s.2.val l₀ l₁) (patch C.walls s.1.val) τ
      (C.occ s.1 s.2) ε z *pieceBlade L.frame s.2.val l₀ l₁ X Y U V
  change _=∑i:Occupied C.occ,F i.val
  rw [C.sum_occupied F (fun s eq=>by dsimp only [F,Density.raw];rw [eq];split <;> simp),Fintype.sum_prod_type]
  let v:=realRows L.frame z
  let s₀:Chamber C.walls:=⟨label C.walls v,⟨v,rg,rfl⟩⟩
  rw [Finset.sum_eq_single s₀]
  · unfold hard transverse;rw [←Finset.sum_coe_sort]
    apply Finset.sum_congr rfl;intro j _
    have ok:(realRows L.frame) z∈patch C.walls s₀.val:=⟨rg,rfl⟩
    dsimp only [F]
    rw [density_raw_on (B:=(realRows L.frame).toContinuousLinearMap) (S:=patch C.walls s₀.val) ok]
    dsimp only [pieceBlade,Catalogue.occ,s₀,v];ring
  · intro s _ neq;apply Finset.sum_eq_zero;intro j _
    have out:(realRows L.frame) z∉patch C.walls s.val:=fun hit=>neq (Subtype.ext hit.2.symm)
    simp [F,Density.raw,out]
  · simp
end EAC.ResultI.StrictCone.Newton16
end
