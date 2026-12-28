import IU11121RowsIterationFusion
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

def DenseBelow (O : Forcing.Order V.toSets) (p D : V.obj) :=
  (∀ w, V.mem w D → Forcing.Refines O w p) ∧
    ∀ q, Forcing.Refines O q p → ∃ w, V.mem w D ∧ Forcing.Refines O w q

def ProjectedColumn (V : ZFCModel.{0}) (D i T : V.obj) :=
  ∀ x v, V.atPair T x v ↔ ∃ w, V.mem w D ∧
    Forcing.Prefix V.toSets w i v ∧ V.atPair w i x

theorem projected_column (d : MeasuredIteration V Z J) (mi : V.mem i J)
    (P : Presentation (d.stages i).forcing) (valid : ∀ w, V.mem w D → d.order.valid w) :
    ∃ T, ProjectedColumn V D i T := by
  obtain ⟨T,rr⟩ := V.relate d.names P.carrier (push D (V.env i))
    (fun z => ∃ w, V.mem w (z 2) ∧ Forcing.Prefix V.toSets w (z 3) (z 1) ∧
      V.atPair w (z 3) (z 0)) (by unfold Forcing.Prefix; sets16410)
  refine ⟨T,?_⟩
  intro x v
  constructor
  · intro m
    obtain ⟨u,y,mu,my,eq⟩ := rr.1 _ m
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
    exact (rr.2 _ _ mu my).mp m
  rintro ⟨w,mw,pv,wx⟩
  have h := valid _ mw
  exact (rr.2 _ _ (h.2 _ _ wx) ((P.valid _).mpr (valid_prefix h.1 mi pv).1)).mpr
    ⟨w,mw,pv,wx⟩

theorem ProjectedColumn.read (col : ProjectedColumn V D i T)
    (g : Generic O G₀) (z : g.Domain) :
    g.mem z (g.name T) ↔ ∃ w v x, V.mem w D ∧ Forcing.Prefix V.toSets w i v ∧
      v ∈ G₀ ∧ V.atPair w i x ∧ g.name x = z := by
  rw [g.members]
  constructor
  · rintro ⟨x,v,vg,m,rfl⟩
    obtain ⟨w,mw,pv,wx⟩ := (col _ _).mp m
    exact ⟨w,v,x,mw,pv,vg,wx,rfl⟩
  rintro ⟨w,v,x,mw,pv,vg,wx,rfl⟩
  exact ⟨x,v,vg,(col _ _).mpr ⟨w,mw,pv,wx⟩,rfl⟩

theorem meet_below (g : Generic O G₀) (ug : u ∈ G₀)
    (dense : ∀ v, Forcing.Refines O v u → ∃ w, Forcing.Refines O w v ∧ V.mem w D) :
    ∃ q ∈ G₀, V.mem q D := by
  obtain ⟨p,pg,h|miss⟩ := g.ground D
  · exact ⟨p,pg,h⟩
  obtain ⟨v,_,vu,vp⟩ := g.directed u ug p pg
  obtain ⟨w,wv,hw⟩ := dense _ vu
  exact (miss w (wv.trans vp) hw).elim

end
end IU11121.Spectra.FreshRows
