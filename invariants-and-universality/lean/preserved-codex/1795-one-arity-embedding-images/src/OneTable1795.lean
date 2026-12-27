import BlockComparison1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Images
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {P A E F D₀ Z δ ν h i k t x y z w b a f β table : S.{u}}
  {g d : Raw.{u}} {H : Hosts V} {N : Clock O}
variable {I : Type u} [Nontrivial I] {X : I → Type u} {v : View M X κ}
  {n : ℕ} {p : Fin n ≃ I} {C : ResultCode M V κ Rl}
variable {clock : Clock (segment M ℵ₀)} {j : ℕ}

/-- One externally supplied order and table. The gauge, test and
embedding are fixed before the basis graph is used. -/
theorem compareTable (c : Frame V m) (norm : Normalized C J L Y H)
    (hh : h ∈ J) (entry : Normalize.Entry V (segment M κ) L Y h (d.indexed (segment M κ) β))
    (s : AdditiveGuest V g) (q : Hom V g d E) (wt : Gauge V g δ Z ν)
    (win : Window C H clock d h f E ν Z i a j)
    (dom : DomainsIn V θ v) (exclude : excludes C H J L Y f table X p)
    (vct : FaceVectors V M X g P A) :
    ∃ F, WordImages H M X p h g d P A E F ∧ H.disagreement h a f F table X M p Rl ∧
      Failure H M X p clock j g h a f F E A table Rl ν ∧ ¬Bounds M X p clock j g A table Rl ν := by
  obtain ⟨F,img⟩ := listedWords c dom p norm hh entry s q vct
  have bad := exclude h hh _ entry i win.index a win.token win.suitable F img.points.data
  have fail := failureOfDisagreement win wt img bad
  exact ⟨F,img,bad,fail,fail.not_bounds⟩

/-- The original roster position, code, basis and host diagram are
retained. The arguments g and E are supplied, never existential outputs. -/
def Comparison (C : ResultCode M V κ Rl) (H : Hosts V)
    (clock : Clock (segment M ℵ₀)) (T J mapping L Y f table : S.{u})
    (X : I → Type u) (p : Fin n ≃ I) :=
  ∀ t ∈ T, ∀ d : Raw, t.Equiv d.code → d.Sound V → d.Alternative V clock →
    ∃ h ∈ J, pairSet h t ∈ mapping ∧ ∃ β ∈ V,
      Normalize.Entry V (segment M κ) L Y h (d.indexed (segment M κ) β) ∧
      Reads H h (d.indexed (segment M κ) β) ∧
      ∀ (g : Raw) (δ Z E : S.{u}), MetricGuest V clock g δ Z → TopEmbedding V g d E →
        ∃ ν, Gauge V g δ Z ν ∧ ∃ i a j, Window C H clock d h f E ν Z i a j ∧
        ∀ P A, FaceVectors V M X g P A → ∃ F,
          WordImages H M X p h g d P A E F ∧ H.disagreement h a f F table X M p Rl ∧
          Failure H M X p clock j g h a f F E A table Rl ν ∧
          ¬Bounds M X p clock j g A table Rl ν

theorem oneTable {T mapping : S.{u}} (c : Frame V m)
    (prep : Prepared V clock (segment M κ) T J mapping L Y)
    (norm : Normalized C J L Y H) (tests : cofinalTests C H J L Y f)
    (dom : DomainsIn V θ v) (exclude : excludes C H J L Y f table X p) :
    Comparison C H clock T J mapping L Y f table X p := by
  intro t ht d e hd alt
  obtain ⟨h,hh,mapped,_,_,_,_,β,hβ,_,_,entry,_⟩ := prep.includes t ht d e hd alt
  refine ⟨h,hh,mapped,β,hβ,entry,(norm.hosts h hh _ entry).1,?_⟩
  intro g δ Z E s q
  obtain ⟨ν,wt⟩ := makeGauge c s
  obtain ⟨i,a,j,win⟩ := selectTest c s wt q tests hh entry
  exact ⟨ν,wt,i,a,j,win,fun _ _ vct =>
    compareTable c norm hh entry s.toAdditiveGuest q.toHom wt win dom exclude vct⟩

end IU1795.Ordinary.Images
end
