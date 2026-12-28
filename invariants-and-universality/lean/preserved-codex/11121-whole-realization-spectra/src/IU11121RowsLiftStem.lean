import IU11121RowsStemProjection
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

theorem lift_with_stem [Countable V.obj] (book : ScaleBook D₀) (mi : V.mem i J)
    (hr : D₀.order.valid r) (pr : Forcing.Prefix V.toSets r i u)
    (g : Generic (D₀.stages i).forcing G₀) (ug : u ∈ G₀)
    (z : g.Domain) (valid : g.mem z (g.name (D₀.stages i).carrier))
    (zr : HasEdge g.mem (g.name (D₀.stages i).relation) z (g.name (V.app r i)))
    (obs : AllAbove (extension (book.table.code i mi) g) z (check (book.table.code i mi) g x)) :
    ∃ s k, Forcing.Refines D₀.order s r ∧ Forcing.Prefix V.toSets s i k ∧ k ∈ G₀ ∧
      g.name (V.app s i) = z ∧ SeesStem D₀ book s i x := by
  let P := book.table.code i mi
  obtain ⟨a,rfl⟩ := as_name g z
  obtain ⟨b,gb,acc⟩ := member_nearby g valid
  obtain ⟨c,gc,cr⟩ := edge_nearby P g zr
  obtain ⟨e,ge,se⟩ := stem_nearby P g obs
  obtain ⟨j,gj,jc,je⟩ := g.directed _ gc _ ge
  obtain ⟨l,gl,lj,lb⟩ := g.directed _ gj _ gb
  obtain ⟨k,gk,ku,kl⟩ := g.directed _ ug _ gl
  obtain ⟨s,sr,ds,ps,ev⟩ := lift_and_set hr mi pr ku
    (x:=a) (fun _ h m => acc _ h (h.weaker _ m _ (kl.trans lb)))
    (fun _ _ h m => cr _ h (h.weaker _ m _ (kl.trans (lj.trans jc))))
  refine ⟨s,k,sr,ps,gk,ev _ g gk,mi,ds,?_⟩
  intro v pv G h vg
  obtain rfl := unique_prefix V.laws ps pv
  rw [ev G h vg]
  exact se _ h (h.weaker _ vg _ (kl.trans (lj.trans je)))

end
end IU11121.Spectra.FreshRows
