module
public import StrictCoordinateMinor16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module Matrix
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Freeze15 Freeze15.Rows FlatSlice16
variable {n:ℕ} {V W:Set (Point n)} {X:Set (Vec n)}
theorem OrdinaryLift.normal_identical (L:OrdinaryLift V W X) (i:Fin 2):
    L.identical (L.A i):=by
  filter_upwards [centers_cont.continuousAt.tendsto (x:=L.v) |>.eventually L.coord] with v eq
  change wt (L.A i) (realVector (L.S (center v)))=0
  rw [←realRows_coord,Ordinary16.rows_re]
  change (integralRows L.A (L.S (center v)) i).re=0
  rw [integralRows_apply,eq]
  change (imagCenter v i).re=0;simp [imagCenter,imagScalar]

theorem ResidualFrame.normal_uses_slow {L:OrdinaryLift V W X} {B:FullBlock L.physical (center L.v)} (F:ResidualFrame L B):
    ∀i j,j∉F.I→(L.A*F.R) i j=0:=by
  obtain ⟨r,rp,an,nz,clean⟩:=L.real_tests
  have near:=countable_real_near L.v (fun (q:{q:Row n//¬L.identical q}) w=>(wt q.val (L.leading w):ℂ)) rp
    (fun q=>an q.val) nz
  obtain ⟨b,yes,br,spl⟩:=(near.self_of_nhds.and_eventually ((show ∀ᶠb in 𝓝 L.v,b∈ball L.v r from ball_mem_nhds L.v rp).and (L.local_split B))).exists
  intro i j oj
  exact ((F.annihilator (L.A i) b (clean b br yes) spl.2.2).mp (L.normal_identical i)) _ oj

theorem ResidualFrame.slow_imaginary {L:OrdinaryLift V W X} {B:FullBlock L.physical (center L.v)} (F:ResidualFrame L B):
    ∀ᶠv in 𝓝 L.v,∀j:F.I,realRows F.S (L.leading v) j.val=0:=by
  apply eventually_all.mpr;intro j
  have support:∀i∉F.I,(Pi.single j.val (1:ℤ):Row (n-B.h)) i=0:=by
    intro i io;rw [Pi.single_eq_of_ne];exact fun e=>io (e ▸ j.property)
  have zero:=(F.ident _).mpr support
  filter_upwards [zero] with b hb
  change wt (Pi.single j.val 1 ᵥ* F.S) (L.leading b)=0 at hb
  rw [Matrix.single_one_vecMul] at hb
  rw [realRows_coord];exact hb

/-- Some two genuine residual quotient coordinates are independent on the
actual two real chart parameters. These are among the coordinates which
have pure imaginary boundary value over the entire imaginary patch. -/
theorem ResidualFrame.slow_minor {L:OrdinaryLift V W X} {B:FullBlock L.physical (center L.v)}
    (F:ResidualFrame L B):
    ∀ᶠ v in 𝓝 L.v,∃e:Fin 2 ↪ F.I,
      Function.Bijective (fun u:WeightCone 2=>fun i:Fin 2=>realRows F.S (L.DAt v u) (e i).val):=by
  filter_upwards [L.local_split B] with v split
  let a (i:F.I):WeightCone 2→ₗ[ℝ]ℝ:=(LinearMap.proj i.val).comp ((realRows F.S).comp (L.DAt v))
  apply coordinate_minor a
  intro u zero
  let z:=L.DAt v u
  have recover:z=realRows F.R (realRows F.S z):=by
    calc z=realRows (B.baseLift*B.L+F.R*F.S) z:=by rw [F.blocks.2.1,rows_one]
         _=realRows (B.baseLift*B.L) z+realRows (F.R*F.S) z:=by ext i;simp [realRows_coord,wt,add_mul,Finset.sum_add_distrib]
         _=_:=by rw [rows_comp,rows_comp,show realRows B.L z=0 from split.2.1 u,map_zero,zero_add]
  rw [←split.1 u];change realRows L.A z=0
  rw [recover,←rows_comp];ext i
  rw [realRows_coord];change (∑j,(((L.A*F.R) i j:ℤ):ℝ)*(realRows F.S z) j)=0
  apply Finset.sum_eq_zero;intro j _
  by_cases sj:j∈F.I
  · rw [show realRows F.S z j=0 from zero ⟨j,sj⟩,mul_zero]
  rw [F.normal_uses_slow i j sj,Int.cast_zero,zero_mul]
end EAC.ResultI.StrictCone.OrdLift16
end
