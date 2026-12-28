import IU11121RowsPlaneLift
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


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

/-- Every interior cut is the rank of a stream. This includes the exceptional
expansions, which cannot be discarded when coding values of arbitrary functions. -/
theorem rank_onto (law : Data V V.omega Y b c g μ) (rank : Ranks V Y b μ l)
    (unit : OpenUnit V (V.app μ Y) i) (mt : V.mem t i) :
    ∃ w, V.mem w Y ∧ V.app l w = t := by
  obtain ⟨ct,ne,sub,_⟩ := (unit _).mp mt
  obtain ⟨A,ma,e,rd⟩ := rank_uniform law rank ct sub
  have na : A ≠ V.empty := by
    intro eq
    rw [eq,law.empty] at e
    exact ne e.symm
  obtain ⟨z,mz,ap,top⟩ := lex_boundary law.alg.1 (law.sub ma)
    (inhabited_of_ne (V:=V) na) V.empty
  refine ⟨z,mz,sub_eq (V:=V) ?_ ?_⟩
  · obtain ⟨L,ml,lo,el⟩ := rank.2 _ mz
    rw [el,← e]
    apply law.mono ml ma
    intro w mw
    obtain ⟨wy,n,mn,first⟩ := (lo _).mp mw
    obtain ⟨r,mr,eq⟩ := ap _ (V.laws.infinity.1.2 _ mn)
    obtain ⟨ry,le,neq⟩ := (rd _).mp mr
    have s := rank_mono law rank wy ry ⟨n,mn,close_right first eq⟩
    refine (rd _).mpr ⟨wy,fun _ m => le _ (s _ m),?_⟩
    intro h
    exact neq (sub_eq (V:=V) le (h ▸ s))
  rw [← e]
  apply rank_upper law rank ma (rank_cut law rank mz)
  intro w mw
  have m := law.sub ma _ mw
  rcases lex_cases ((law.alg.1 _).mp m) ((law.alg.1 _).mp mz) with rfl|lt|lt
  · exact fun _ h => h
  · exact rank_mono law rank m mz lt
  exact ((top _ mw).1 rfl lt).elim

theorem rank_section (law : Data V V.omega Y b c g μ) (rank : Ranks V Y b μ l)
    (unit : OpenUnit V (V.app μ Y) i) :
    ∃ f, V.Map f i Y ∧ ∀ t, V.mem t i → V.app l (V.app f t) = t := by
  obtain ⟨r,rd⟩ := V.relate i Y (V.env l)
    (fun z => V.atPair (z 2) (z 1) (z 0)) (by sets16410)
  obtain ⟨_,ml⟩ := rank.1
  obtain ⟨f,mf,ev⟩ := select rd (by
    intro t mt
    obtain ⟨w,mw,rfl⟩ := rank_onto law rank unit mt
    exact ⟨w,mw,(ml.2 _ mw).2⟩)
  exact ⟨f,mf,fun _ m => map_at ml (ev _ m)⟩

def StreamReading (V : ZFCModel.{0}) (X b μ Y c p q : V.obj) :=
  ∀ F, V.Map F Y Y → ∃ A T, V.sub A X ∧
    (∀ w v, V.mem w A → V.mem v A → V.app p w = V.app p v → V.app q w = V.app q v) ∧
    IU11122.NoNullHull V b μ A ∧ Meas V.toSets X b Y c T ∧
    ∀ w, V.mem w A → V.app F (V.app p w) = V.app T w

end
end IU11121.Spectra.FreshRows
