module
public import StrictOrdinaryCodeSeed16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Return14 Normal14 Freeze15 Freeze15.Rows Phase15
open EAC.ResultI.Count Count.HP Count.HP.Geo Count.HP.Uniform Count.HP.Uniform.SurfaceCount
variable {n:ℕ} {V W:Set (Point n)} {X:Set (Vec n)}
variable {L:OrdinaryLift V W X} {B:FullBlock L.physical (center L.v)} {F:ResidualFrame L B} {b:WeightCone 2}

theorem CoordinatesAt.coded_inverse (C:CoordinatesAt F b)
    (cs:CodedPuncturedAt L.S (center b)):CodedPuncturedAt (L.S ∘ C.G) (center C.v):=by
  obtain ⟨A,sc,good⟩:=cs
  obtain ⟨r,rp,valid⟩:=Metric.mem_nhds_iff.mp (good.and C.left)
  let δ:=r/4
  have dp:0<δ:=by dsimp [δ];positivity
  let near (u:Vec 3):=inBox (boxWrite (center b) δ u)
  have small {u:Vec 3} (hu:near u):u∈ball (center b) r:=by
    apply (dist_pi_lt_iff rp).mpr;intro i
    have hh:=read_dist (center b) dp hu i
    rw [read_write _ dp] at hh
    dsimp [δ] at hh;linarith
  have around:∀ᶠu in 𝓝 (center b),near u:=by
    filter_upwards [Metric.ball_mem_nhds (center b) dp] with u h
    exact write_box _ _ dp (fun j=>((dist_pi_lt_iff dp).mp h j).le)
  let q (u:Vec 3)(y:Vec n):Vec 3:=Fin.cons (u 0) (F.pick C.e y)
  let D:Set (Vec 3 × Vec n):={p|∃u,near u ∧(u,p.2)∈A ∧q u p.2=p.1}
  refine ⟨D,?_,?_⟩
  · intro α U z y hz hy
    apply complex_ex
    let u (a:α×Point 3):Vec 3:=a.2.1
    have uf (i):Expr false (extra U 3) (fun a=>u a i):=.var (.inr ⟨.inl i,rfl⟩)
    apply (Uniform.box_form (write_form (center b) δ uf)).conj
    apply (sc uf (fun j=>ec_old (hy j) 3)).conj
    have qf (i):Expr false (extra U 3) (fun a=>q (u a) (y a.1) i):=by
      cases i using Fin.cases with
      | zero=>exact uf 0
      | succ j=>
        change Expr false _ (fun a:α×Point 3=>(integralRows F.S (y a.1)) (C.e j).val)
        simp only [integralRows_apply]
        exact Expr.sum Finset.univ _ (fun k=>(Expr.const _).mul (ec_old (hy k) 3))
    exact (Form.all _ (fun i=>Form.eq (qf i) (ec_old (hz i) 3))).congr (fun a=>funext_iff.symm)
  have gt:Tendsto C.G (𝓝 (center C.v)) (𝓝 (center b)):=by simpa only [C.atv] using C.analyticG.continuousAt.tendsto
  filter_upwards [gt.eventually around,C.right] with z gz rz nt y
  constructor
  · rintro ⟨u,nearby,on,eq⟩
    change q u y=z at eq
    have un:u 0≠0:=(congrFun eq 0).trans_ne nt
    obtain ⟨a,i⟩:=valid (small nearby)
    obtain rfl: y=L.S u:=(a un _).mp on
    have iz:C.G z=u:=by rw [←eq];exact i
    exact congrArg L.S iz.symm
  · rintro rfl
    exact ⟨C.G z,gz,((valid (small gz)).1 (rz.2 ▸ nt) _).mpr rfl,rz.1⟩

theorem CoordinatesAt.coded_physical (C:CoordinatesAt F b) (cs:CodedPuncturedAt L.S (center b)):
    CodedPuncturedAt (L.physical ∘ C.G) (center C.v):=by
  let T (z:Vec 3) (y:Vec n):Vec n:=(z 0^L.m)⁻¹ • y
  have ct:codedMap T:=by
    intro α U z y hz hy i
    change Expr false _ (fun a=>(z a 0^L.m)⁻¹ * y a i)
    simpa only [one_div] using ((Expr.const 1).div (expr_pow (hz 0) L.m)).mul (hy i)
  obtain ⟨A,code,hit⟩:=coded_transform (C.coded_inverse cs) T ct
  refine ⟨A,code,?_⟩
  filter_upwards [hit,C.right] with z h r nt y
  change ((z,y)∈A ↔ y=((C.G z) 0^L.m)⁻¹ • L.S (C.G z))
  rw [r.2];exact h nt y

theorem ResidualFrame.coded_coordinates (F:ResidualFrame L B) (surf:Surface V):
    ∀ᶠ c in 𝓝 L.v,∃ᶠ b in 𝓝 c,∀C:CoordinatesAt F b,
      CodedPuncturedAt (L.physical ∘ C.G) (center C.v):=by
  filter_upwards [L.coded_centers surf] with c many
  exact many.mono (fun _ good C=>C.coded_physical good)
end EAC.ResultI.StrictCone.OrdLift16
end
