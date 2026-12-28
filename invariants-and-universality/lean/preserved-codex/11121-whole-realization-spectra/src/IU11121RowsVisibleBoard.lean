import IU11121RowsRecordedBoard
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

variable {L₀ L₁ Y₀ Y₁ : V.obj}

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

variable {R₀ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → Prop}

variable {R₁ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → M.obj → Prop}

variable {G' : Set V.obj} {U₃ X₃ Y₃ F₃ : W.obj}

variable {gᵢ : Generic (D₀.stages i).forcing (PrefixFilter D₀ G₀ i)}
    {Pᵢ : Presentation (D₀.stages i).forcing}
    {mᵢ : (extension Pᵢ gᵢ).obj → W.obj}
    {Φᵢ Nᵢ : (extension Pᵢ gᵢ).obj}

theorem calibrated_generic [Countable V.obj] (gen : Generic D₀.order G₀)
    (mi : V.mem i J)
    (cal : Calibrates (extension Pᵢ gᵢ) κ (gᵢ.name (D₀.stages i).carrier)
      (gᵢ.name (D₀.stages i).relation) Φᵢ Nᵢ) :
    Generic (InternalTree.order (extension Pᵢ gᵢ).toSets κ Φᵢ Nᵢ)
      (CoordinateFilter D₀ G₀ i gᵢ) := by
  obtain ⟨p,hp,_⟩ := full_condition (normalized Pᵢ gᵢ) κ cal.1
  exact coordinate_generic gen mi gᵢ Pᵢ (Q:=InternalTree.order (extension Pᵢ gᵢ).toSets κ Φᵢ Nᵢ)
    cal.2.1 (fun x y => (edge_equiv (extension Pᵢ gᵢ) _ _ _).trans (cal.2.2 x y)) ⟨p,hp⟩

theorem Visible.board [Countable V.obj] (gen : Generic D₀.order G₀)
    (mi : V.mem i J) (view : Visible D₀ G₀ i G')
    (bc : BaseChange V W ι) (inside : ContainsFilter V W ι G' H₁)
    (pc : BaseChange (extension Pᵢ gᵢ) W mᵢ)
    (ev : ∀ x, mᵢ (gᵢ.name x) = evaluate W U₃ (ι x))
    (cal : Calibrates (extension Pᵢ gᵢ) κ (gᵢ.name (D₀.stages i).carrier)
      (gᵢ.name (D₀.stages i).relation) Φᵢ Nᵢ) :
    ∃ F, Board W H₁ U₃ (ι i) F := by
  let M := extension Pᵢ gᵢ
  have co := calibrated_generic gen mi cal
  apply board_exists W H₁ U₃ (ι i) (mᵢ (tower M M.omega 3))
  intro k mk
  obtain ⟨a,ma,rfl⟩ := pc.naturals mk
  obtain ⟨q,mq,y,my,ry⟩ := root_meeting (normalized Pᵢ gᵢ) cal.1 co ma
  obtain ⟨T,r,tr,_,_⟩ := co.valid _ mq
  obtain ⟨p,mp,d,e⟩ := mq
  have b := (cal.2.2 _ _).mp ((edge_equiv M _ _ _).mp e)
  obtain ⟨U,t,tt,_,_⟩ := b.1
  have m := refined_domain tr tt b.2.2 _ tt.2.1
  have rv := (root_value tt).mpr ((tr.2.2 _ m).1 _ ((root_value tr).mp ry))
  obtain ⟨p',mp',a'⟩ := view.rows _ mp d
  refine ⟨_,(pc.mem _ _).mpr my,_,_,_,(inside.read bc _).mpr mp',
    (bc.edge _ _ _).mpr a',?_,rv.up pc⟩
  rw [ev]
  exact evaluated _ _ _

theorem matrix_unique (sc : Scale V.toSets Φ N)
    (gen : Generic (InternalTree.order V.toSets κ Φ N) G₀)
    (bc : BaseChange V W ι) (a : GenericMatrix V G₀ W ι F₃)
    (b : GenericMatrix V G₀ W ι X₃) : F₃ = X₃ := by
  obtain ⟨_,mf⟩ := a.1
  obtain ⟨_,mx⟩ := b.1
  have sub : W.sub F₃ X₃ := by
    intro z mz
    obtain ⟨i,mi,rfl⟩ := mf.1 _ mz
    obtain ⟨k,mk,rfl⟩ := bc.naturals mi
    obtain ⟨p,mp,y,r,e⟩ := a.2 k mk
    obtain ⟨T,t,tr,_,_⟩ := gen.valid _ mp
    rw [e]
    exact matrix_root sc gen bc b mp tr _ ((bc.edge _ _ _).mpr ((root_value tr).mp r))
  exact W.laws.ext _ _ fun _ => ⟨fun e => sub _ e,fun e => by
    obtain ⟨i,mi,rfl⟩ := mx.1 _ e
    rw [map_at mx (sub _ (mf.2 _ mi).2)]
    exact (mf.2 _ mi).2⟩

end
end IU11121.Spectra.FreshRows
