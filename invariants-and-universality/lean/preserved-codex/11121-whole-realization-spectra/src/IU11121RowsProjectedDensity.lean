import IU11121RowsProjectedColumn
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

theorem project_below [Countable V.obj] (d : MeasuredIteration V Z J)
    (mi : V.mem i J) (P : Presentation (d.stages i).forcing)
    (hp : d.order.valid p) (dp : Dom V.toSets p i) (pr : Forcing.Prefix V.toSets p i u)
    (dense : DenseBelow d.order p D) (col : ProjectedColumn V D i T)
    (g : Generic (d.stages i).forcing G₀) (ug : u ∈ G₀)
    (valid : g.mem (g.name x) (g.name (d.stages i).carrier))
    (edge : HasEdge g.mem (g.name (d.stages i).relation) (g.name x) (g.name (V.app p i))) :
    ∃ y, g.mem y (g.name T) ∧
      HasEdge g.mem (g.name (d.stages i).relation) y (g.name x) := by
  let e := (d.stages i).relation
  obtain ⟨S,hS⟩ := V.cut P.carrier (push T (push P.edges (push x (V.env e))))
    (fun z => ∃ y, V.atPair (z 1) y (z 0) ∧ stageBelow V (z 2) (z 0) y (z 3) (z 4))
    (ZFCModel.D.some ((ZFCModel.D.atPair V 2 0 1).both (dBelow V 3 1 0 4 5)))
  obtain ⟨a,ag,ca⟩ := member_nearby g valid
  obtain ⟨b,bg,cb⟩ := edge_nearby P g edge
  obtain ⟨c,cg,ca',cb'⟩ := g.directed a ag b bg
  obtain ⟨r,rg,rc,ru⟩ := g.directed c cg u ug
  obtain ⟨z,zg,mz⟩ := meet_below (D:=S) g rg (by
    intro v vr
    obtain ⟨s,sp,ds,ps,ev⟩ := lift_and_set hp mi pr (vr.trans ru)
      (x:=x) (fun G l vg => ca G l (l.weaker _ vg _ (vr.trans (rc.trans ca'))))
      (fun _ G l vg => cb G l (l.weaker _ vg _ (vr.trans (rc.trans cb'))))
    obtain ⟨w,mw,ws⟩ := dense.2 s sp
    obtain ⟨t,pt⟩ := prefix_exists V w i
    obtain ⟨tv,h⟩ := ws.2.2.2 _ mi _ _ pt ps
    have sw : Supported V J w := ws.1.1.1
    have tw := sw.at ((dense.1 _ mw).2.2.1 i dp)
    refine ⟨t,tv,(hS _).mpr ⟨(P.valid _).mpr tv.1,_,(col _ _).mpr ⟨w,mw,pt,tw⟩,
      (below_iff P tv.1).mpr ?_⟩⟩
    intro G l tg
    have et := h ds G l tg
    rw [ev G l (l.weaker _ tg _ tv)] at et
    exact et)
  obtain ⟨_,y,m,ev⟩ := (hS _).mp mz
  exact ⟨_,(g.members _ _).mpr ⟨y,z,zg,m,rfl⟩,(below_iff P (g.valid _ zg)).mp ev _ g zg⟩

theorem projected_density [Countable V.obj] (mi : V.mem i J)
    (P : Presentation (D₀.stages i).forcing) (hp : D₀.order.valid p) (dp : Dom V.toSets p i)
    (pr : Forcing.Prefix V.toSets p i u)
    (dense : DenseBelow D₀.order p D) (col : ProjectedColumn V D i T)
    (g : Generic (D₀.stages i).forcing G₀) (ug : u ∈ G₀)
    {Φ N : g.Domain}
    (cal : Calibrates (extension P g) κ (g.name (D₀.stages i).carrier)
      (g.name (D₀.stages i).relation) Φ N) :
    DenseUnder (extension P g) κ Φ N (g.name (V.app p i)) (g.name T) := by
  have rel (x y) := (edge_equiv (extension P g) (g.name (D₀.stages i).relation) x y).trans
    (cal.2.2 x y)
  have cp := (cal.2.1 (g.name (V.app p i))).mp ((valid_prefix hp.1 mi pr).2 dp _ g ug)
  intro q cq qp
  obtain ⟨x,rfl⟩ := as_name g q
  obtain ⟨y,m,h⟩ := project_below (x:=x) D₀ mi P hp dp pr dense col g ug
    ((cal.2.1 _).mpr cq) ((rel _ _).mpr ⟨cq,cp,qp⟩)
  exact ⟨y,m,((rel y (g.name x)).mp h).1,((rel y (g.name x)).mp h).2.2⟩

end
end IU11121.Spectra.FreshRows
