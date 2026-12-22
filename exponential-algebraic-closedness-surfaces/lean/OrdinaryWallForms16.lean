module
public import OrdinaryWallMoments16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Toric16.General16
variable {n d e:ℕ} {W:Set (Point n)}
def normalArg (B:Rows d n)(j:Branch d n)(x:WeightCone n):WeightCone n:=x-j (realRows B x)
def softPiece (L:Layout W d)(c:Branch d n→ℕ)(l₀ l₁:Cut n)(ρ:WeightCone n→ℝ)
    (x X Y U V:WeightCone n):ℝ:=∑j∈L.jets,(c j:ℝ)*stripBlade L.frame j l₀ l₁ X Y*
       (ρ (normalArg L.frame j x)*stripBlade L.frame j l₀ l₁ U V)

theorem cluster_form (L:Layout W d)(a b:Branch d n→ℕ)(o u:WeightCone d)(p:WeightCone n)(f:Cut d)
    (tr:f u≠0)(bal:vectorFlux L.jets a o u p=vectorFlux L.jets b o u p)
    (same:∀j∈cluster L.jets o p,∀k∈cluster L.jets o p,∀z∈f.ker,j z=k z)
    (l₀ l₁:Cut n)(ρ:WeightCone n→ℝ)(x X Y U V:WeightCone n)
    (wx:realRows L.frame x∈f.ker)(wu:realRows L.frame U∈f.ker)(wv:realRows L.frame V∈f.ker):
    let val:=fun j:Branch d n=>ρ (normalArg L.frame j x)*stripBlade L.frame j l₀ l₁ U V
    (∑j∈cluster L.jets o p,(a j:ℝ)*stripBlade L.frame j l₀ l₁ X Y*val j)=
      ∑j∈cluster L.jets o p,(b j:ℝ)*stripBlade L.frame j l₀ l₁ X Y*val j:=by
  intro val;by_cases emp:(cluster L.jets o p).Nonempty
  · obtain ⟨k,hk⟩:=emp
    have eq (j)(hj:j∈cluster L.jets o p):val j=val k:=by
      dsimp [val,normalArg,stripBlade];rw [same j hj k hk _ wx,same j hj k hk _ wu,same j hj k hk _ wv]
    have read (c:Branch d n→ℕ): (∑j∈cluster L.jets o p,(c j:ℝ)*stripBlade L.frame j l₀ l₁ X Y*val j)=
       (∑j∈cluster L.jets o p,(c j:ℝ)*stripBlade L.frame j l₀ l₁ X Y)*val k:=by
      rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro j hj;rw [eq j hj]
    rw [read,read,flux_blade L a b o u p f tr bal same l₀ l₁ X Y]
  simp [Finset.not_nonempty_iff_eq_empty.mp emp]

/-- The ordinary semipositive split four-form, thickened by any prescribed
density in the actual quotient direction, has matching tangential traces at
every smooth real wall, not merely matching weighted counts. -/
theorem Catalogue.wall_form {L:Layout W d}(C:Catalogue L)(m:Model W e)(ih:Fin d)(f:Cut d)
    (o:WeightCone d)(r:Fin d→ℕ)(tr:f (direction r)≠0)(mv:mobile o (direction r))
    (cross:SimpleAlong C.walls o (direction r))
    (sep:∀j∈L.jets,∀k∈L.jets,j o=k o→∀z∈f.ker,j z=k z)
    (l₀ l₁:Cut n)(ρ:WeightCone n→ℝ)(x X Y U V:WeightCone n)
    (wx:realRows L.frame x∈f.ker)(wu:realRows L.frame U∈f.ker)(wv:realRows L.frame V∈f.ker):
    softPiece L (C.mass (side C.walls o (direction r))) l₀ l₁ ρ x X Y U V =
      softPiece L (C.mass (side C.walls o (-(direction r)))) l₀ l₁ ρ x X Y U V:=by
  let S:=L.jets.image (fun j=>j o)
  have part (g:Branch d n→ℝ): (∑p∈S,∑j∈cluster L.jets o p,g j)=∑j∈L.jets,g j:=
     Finset.sum_fiberwise_of_maps_to (fun j h=>Finset.mem_image_of_mem _ h) g
  unfold softPiece;rw [←part,←part];apply Finset.sum_congr rfl;intro p hp
  apply cluster_form L _ _ o _ p f tr (C.balance m ih o r mv cross p) _ l₀ l₁ ρ x X Y U V wx wu wv
  intro j hj k hk
  obtain ⟨jf,eqj⟩:=Finset.mem_filter.mp hj;obtain ⟨kf,eqk⟩:=Finset.mem_filter.mp hk
  exact sep j jf k kf (eqj.trans eqk.symm)
end EAC.ResultI.StrictCone.Newton16
end
