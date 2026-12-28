import IU11121RowsLiftStem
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

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

theorem local_stem_choice [Countable V.obj] (d : MeasuredIteration V Z J)
    (book : ScaleBook d) (mi : V.mem i J) (next : V.mem (V.succ i) J)
    (cal : StageCalibration (book.table.code i mi) κ (d.stages i).carrier (d.stages i).relation x y)
    (valD : ∀ w, V.mem w D → d.order.valid w)
    (tag : TaggedColumn V (book.table.code i mi).carrier i D T)
    (rq : Forcing.Refines d.order r q) (dq : Dom V.toSets q i)
    (pr : Forcing.Prefix V.toSets r i u)
    (g : Generic (d.stages i).forcing G₀) (ug : u ∈ G₀) (mf : V.Map F X D)
    (lab : LevelLabels (extension (book.table.code i mi) g) κ
      (g.name x) (g.name y) (g.name (V.app q i)) (g.name T)
      (check (book.table.code i mi) g k) (check (book.table.code i mi) g X)
      (check (book.table.code i mi) g F)) :
    ∃ s a, Forcing.Refines d.order s r ∧ V.mem a X ∧ SeesStem d book s i a ∧
      PrefixStep V d.stages (V.succ i) s (V.app F a) := by
  let P := book.table.code i mi
  obtain ⟨v,pv⟩ := prefix_exists V q i
  obtain ⟨sc,car,ed⟩ := cal _ g
  have bc := ground_change P g
  have rel (a b : g.Domain) :=
    (edge_equiv (extension P g) (g.name (d.stages i).relation) a b).trans (ed a b)
  obtain ⟨cr,_,le⟩ := (rel _ _).mp ((rq.2.2.2 _ mi _ _ pr pv).2 dq _ g ug)
  obtain ⟨a,b,z,U,l,ma,m,cz,tr,al,zr,zb⟩ :=
    lab.choose (normalized P g) sc (bc.map mf) cr le
  obtain ⟨c,mc,rfl⟩ := (bc.members _ _).mp ma
  rw [bc.app mf mc] at m
  obtain ⟨w,t,n,mw,pt,gt,wn,eq,rfl⟩ :=
    (tag.read P g (J:=J) (fun _ v => (valD _ v).1.1) _ _).mp m
  obtain rfl := bc.inject eq
  have sw : Supported V J (V.app F c) := (valD _ mw).1.1
  have cw := (car (g.name n)).mp ((valid_prefix (valD _ mw).1 mi pt).2 ⟨_,wn⟩ _ g gt
    |> (fun h => by rw [sw.eval wn] at h;exact h))
  obtain ⟨v',t',vr,pv',gt',ev,seen⟩ := lift_with_stem book mi rq.1 pr g ug z
    ((car z).mpr cz) ((rel _ _).mpr ⟨cz,cr,zr⟩) ((above_iff tr).mpr al)
  have zv : HasEdge g.mem (g.name (d.stages i).relation) z (g.name (V.app v' i)) := by
    rw [ev]
    exact (rel _ _).mpr ⟨cz,cz,InternalTree.refl _ _⟩
  rw [← sw.eval wn] at cw zb
  obtain ⟨s,sv,step⟩ := joint_choice d mi next P vr.1 (valD _ mw) pv' pt g gt' gt
    z ((car z).mpr cz) zv ((rel _ _).mpr ⟨cz,cw,zb⟩)
  exact ⟨s,c,sv.trans vr,mc,seen.strengthen sv,step⟩

end
end IU11121.Spectra.FreshRows
