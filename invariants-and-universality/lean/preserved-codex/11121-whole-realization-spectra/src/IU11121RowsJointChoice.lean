import IU11121RowsOneMore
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

variable {R : V.obj} {st : Forcing.Stage V.toSets}

theorem joint_choice [Countable V.obj] (d : MeasuredIteration V Z J)
    (mi : V.mem i J) (next : V.mem (V.succ i) J) (P : Presentation (d.stages i).forcing)
    (hr : d.order.valid r) (hw : d.order.valid w)
    (pr : Forcing.Prefix V.toSets r i u) (pw : Forcing.Prefix V.toSets w i v)
    (g : Generic (d.stages i).forcing G₀) (ug : u ∈ G₀) (vg : v ∈ G₀)
    (x : g.Domain) (valid : g.mem x (g.name (d.stages i).carrier))
    (xr : HasEdge g.mem (g.name (d.stages i).relation) x (g.name (V.app r i)))
    (xw : HasEdge g.mem (g.name (d.stages i).relation) x (g.name (V.app w i))) :
    ∃ s, Forcing.Refines d.order s r ∧ PrefixStep V d.stages (V.succ i) s w := by
  obtain ⟨a,rfl⟩ := as_name g x
  obtain ⟨b,bg,acc⟩ := member_nearby g valid
  obtain ⟨c,cg,cr⟩ := edge_nearby P g xr
  obtain ⟨e,eg,ew⟩ := edge_nearby P g xw
  obtain ⟨h,hg,hu,hv⟩ := g.directed _ ug _ vg
  obtain ⟨j,jg,jc,je⟩ := g.directed _ cg _ eg
  obtain ⟨l,lg,lj,lb⟩ := g.directed _ jg _ bg
  obtain ⟨k,_,kh,kl⟩ := g.directed _ hg _ lg
  obtain ⟨s,sr,ds,ps,ev⟩ := lift_and_set hr mi pr (kh.trans hu)
    (x:=a) (fun _ z m => acc _ z (z.weaker _ m _ (kl.trans lb)))
    (fun _ _ z m => cr _ z (z.weaker _ m _ (kl.trans (lj.trans jc))))
  refine ⟨s,sr,next_extension d mi next sr.1 hw ps pw (kh.trans hv) ds ?_⟩
  intro G l kg
  rw [ev G l kg]
  exact ew G l (l.weaker _ kg _ (kl.trans (lj.trans je)))

theorem local_choice [Countable V.obj] (d : MeasuredIteration V Z J)
    (mi : V.mem i J) (next : V.mem (V.succ i) J) (P : Presentation (d.stages i).forcing)
    (cal : StageCalibration P κ (d.stages i).carrier (d.stages i).relation x y)
    (val : ∀ w, V.mem w B → d.order.valid w)
    (col : ProjectedColumn V B i T)
    (rq : Forcing.Refines d.order r q) (dq : Dom V.toSets q i)
    (pr : Forcing.Prefix V.toSets r i u)
    (g : Generic (d.stages i).forcing G₀) (ug : u ∈ G₀)
    (rd : TreeReads (extension P g) κ (g.name x) (g.name y) (g.name (V.app q i)) (g.name T)) :
    ∃ s w, Forcing.Refines d.order s r ∧ V.mem w B ∧ PrefixStep V d.stages (V.succ i) s w := by
  obtain ⟨v,pv⟩ := prefix_exists V q i
  obtain ⟨sc,car,ed⟩ := cal _ g
  have rel (a b : g.Domain) :=
    (edge_equiv (extension P g) (g.name (d.stages i).relation) a b).trans (ed a b)
  obtain ⟨cr,_,le⟩ := (rel _ _).mp ((rq.2.2.2 _ mi _ _ pr pv).2 dq _ g ug)
  obtain ⟨a,z,m,ca,cz,zr,za⟩ := rd.covers (normalized P g) sc cr le
  obtain ⟨w,t,b,mw,pt,tg,wb,rfl⟩ := (col.read g a).mp m
  have sw : Supported V J w := (val _ mw).1.1
  rw [← sw.eval wb] at ca za
  obtain ⟨s,sr,l⟩ := joint_choice d mi next P rq.1 (val _ mw) pr pt g ug tg z
    ((car z).mpr cz) ((rel _ _).mpr ⟨cz,cr,zr⟩) ((rel _ _).mpr ⟨cz,ca,za⟩)
  exact ⟨s,w,sr,mw,l⟩

end
end IU11121.Spectra.FreshRows
