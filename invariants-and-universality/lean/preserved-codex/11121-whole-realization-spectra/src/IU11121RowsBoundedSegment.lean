import IU11121RowsSegmentCode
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


variable {st : V.obj → Forcing.Stage V.toSets}
  {J₀ C₀ E₀ A₀ R₀ B₀ : V.obj}

variable (tab : StageTable V st J₀ C₀ E₀ A₀ R₀)
include tab
variable [Countable V.obj]

/-- A ground set of names sufficient simultaneously at every stage and a
set-sized countable support order over it. The empty condition is admissible
whenever the preceding orders contain the empty condition. -/
theorem bounded_segment (start : ∀ i, V.mem i J₀ → (st i).forcing.valid V.empty) :
    ∃ B₀, (∀ i, V.mem i J₀ → ∀ a, ∃ n, V.mem n B₀ ∧
      ∀ G (g : Generic (st i).forcing G),
        g.mem (g.name a) (g.name (st i).carrier) → g.name n = g.name a) ∧
    ∃ P : Presentation (V := V) (smallSegment V st J₀ B₀),
    ∃ G, V.empty ∈ G ∧ ∃ g : Generic (smallSegment V st J₀ B₀) G,
      Countable (extension P g).obj ∧ StandardApp (extension P g) ∧
      (∀ x, ∃ τ, (extension P g).Val (filterObj P g) (check P g τ) x) ∧
      ∀ (σ : ℕ → V.obj) (φ : Formula), φ.holds g.mem (g.name ∘ σ) ↔ Seen G (Forces (smallSegment V st J₀ B₀) σ φ) := by
  obtain ⟨B,bd⟩ := table_name_set tab
  obtain ⟨P⟩ := present_segment tab B
  have nil (t) : V.sub V.empty t := fun z h => (V.laws.empty_spec z h).elim
  have mp : V.Map V.empty V.empty B := ⟨fun z h => (V.laws.empty_spec z h).elim,
    fun z h => (V.laws.empty_spec z h).elim⟩
  have init : (smallSegment V st J₀ B).valid V.empty := by
    refine ⟨⟨⟨_,_,nil _,sub_bound (M := V) (nil _),mp⟩,?_⟩,fun _ _ h =>
      (V.laws.empty_spec _ h).elim⟩
    intro i hi
    refine ⟨V.empty,fun t => ⟨fun m => (V.laws.empty_spec t m).elim,And.left⟩,
      start _ hi,?_⟩
    rintro ⟨x,hx⟩
    exact (V.laws.empty_spec _ hx).elim
  obtain ⟨G,m,g,c,_,v,t⟩ := presented_extension P init
  exact ⟨B,bd,P,G,m,g,c,normalized P g,v,t⟩

end
end IU11121.Spectra.FreshRows
