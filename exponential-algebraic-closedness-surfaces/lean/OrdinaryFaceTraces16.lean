module
public import OrdinarySimpleWalls16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Toric16.General16
variable {d n e:ℕ} {W:Set (Point n)}
def switch (H:Finset (Cut d))(i:↥H)(v:WeightCone d)(b:Bool):Code H:=
  fun k=>if k=i then b else decide (0<k.val v)

/-- The matching tangential traces apply at any point of a genuine
single-wall face, even if different graph branches happen to coalesce there.
The only excluded locus consists of cuts by another, distinct base wall. -/
theorem Catalogue.face_trace {L:Layout W d}(C:Catalogue L)(m:Model W e)(ih:Fin d)
    (i:↥C.walls)(v:WeightCone d)(zero:v∈i.val.ker)(other:∀k:↥C.walls,k≠i→k.val v≠0)
    (l₀ l₁:Cut n)(ρ:WeightCone n→ℝ)(x X Y U V:WeightCone n)
    (wx:realRows L.frame x∈i.val.ker)(wu:realRows L.frame U∈i.val.ker)(wv:realRows L.frame V∈i.val.ker):
    softPiece L (C.mass (switch C.walls i v true)) l₀ l₁ ρ x X Y U V =
      softPiece L (C.mass (switch C.walls i v false)) l₀ l₁ ρ x X Y U V:=by
  let f:=i.val
  have fn:f≠0:=fun z=>C.reduced (z ▸ i.2)
  obtain ⟨r,tr⟩:=positive_transverse fn
  let u:=direction r
  let I:={k:↥C.walls//k≠i}
  let G:=⋂k:I,({z:f.ker|0<k.val.val z.val*k.val.val v})
  have op:IsOpen G:=isOpen_iInter_of_finite (fun k:I=>isOpen_lt continuous_const ((k.val.val.continuous_of_finiteDimensional.comp continuous_subtype_val).mul continuous_const))
  have ne:G.Nonempty:=⟨⟨v,zero⟩,mem_iInter.mpr fun k=>mul_self_pos.mpr (other k.val k.2)⟩
  obtain ⟨o,hg,mv,sep⟩:=wall_separating_sample L.jets f u tr op ne
  have oz:i.val o.val=0:=o.2
  have nz (k:↥C.walls)(ki:k≠i):0<k.val o.val*k.val v:=mem_iInter.mp hg ⟨k,ki⟩
  have cr:SimpleAlong C.walls o.val u:=by
    intro g gf eq
    by_cases ki:(⟨g,gf⟩:↥C.walls)=i
    · rw [show g=i.val from congrArg Subtype.val ki];exact tr
    have a:=nz ⟨g,gf⟩ ki;change 0<g o.val*g v at a;rw [eq,zero_mul] at a;exact False.elim (lt_irrefl 0 a)
  have sign (w:WeightCone d):side C.walls o.val w=switch C.walls i v (decide ((0:ℝ) < (i.val : Cut d) w)):=by
    funext k;by_cases ki:k=i
    · subst k;simp [side,switch,oz]
    have p:=nz k ki
    rcases mul_pos_iff.mp p with ⟨a,b⟩|⟨a,b⟩
    · simp [side,switch,ki,a,b]
    simp [side,switch,ki,a.not_gt,a.ne,b.not_gt]
  have eq:=C.wall_form m ih i.val o.val r tr mv cr
     (fun j jf k kf=>(sep j jf k kf).mp) l₀ l₁ ρ x X Y U V wx wu wv
  rw [sign,sign,map_neg] at eq
  change i.val (direction r)≠0 at tr
  rcases lt_or_gt_of_ne tr with l|h
  · simpa [l.not_gt,l] using eq.symm
  simpa [h,h.not_gt] using eq
end EAC.ResultI.StrictCone.Newton16
end
