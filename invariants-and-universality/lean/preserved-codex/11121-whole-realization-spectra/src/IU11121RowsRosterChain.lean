import IU11121RowsLiftRoster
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

variable {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

open IU11121 (Ratio PosRat RatLT Inc FiniteSubset Cylinder Generated Diff UnionSeq)

variable {it : MeasuredIteration V Z V.omegaTwo}

open IU11121 (Meas Pre ProdSet Probability UnionOf)

variable {Z' b' c' g' μ' O₁ a' : W.obj}

theorem AgreesField.chain {τ : W.obj → W'.obj} {π : V.obj → W'.obj} {a'' X'' : W'.obj}
    (h : BaseChange V W ι) (l : BaseChange W W' τ) (comm : ∀ x, τ (ι x) = π x)
    (sp : Space V J X) (sp' : Space W (ι J) Z') (sp'' : Space W' (π J) X'')
    (r : AgreesField V W ι X a a') (r' : AgreesField V W' π X a a'')
    (m : ∀ i, W.mem i W.omega → Local W (ι J) Z' (W.app a' i))
    (m' : ∀ i, W'.mem i W'.omega → Local W' (π J) X'' (W'.app a'' i)) :
    AgreesField W W' τ Z' a' a'' := by
  intro i mi
  obtain ⟨j,mj,rfl⟩ := h.naturals mi
  rw [← comm] at sp''
  have ma := m' _ ((l.nat _).mpr mi)
  rw [← comm] at ma
  obtain ⟨B,mb,ev⟩ := l.down_local sp' sp'' ma
  have eq (x) (mx : V.mem x X) : W.mem (ι x) B ↔ W.mem (ι x) (W.app a' (ι j)) := by
    have mx' := h.bit_space sp sp' (show V.sub X X from fun _ k => k) _ ((h.mem _ _).mpr mx)
    rw [← ev _ mx',comm x,comm j,r _ mj _ mx,r' _ mj _ mx]
  have sub := h.local_imp sp sp' mb (m _ mi) (fun _ k => (eq _ k).mp)
  have back := h.local_imp sp sp' (m _ mi) mb (fun _ k => (eq _ k).mpr)
  exact fun _ mx => (ev _ mx).trans ⟨sub _,back _⟩

def CloseList (V : ZFCModel.{0}) (X a u S : V.obj) :=
  V.Map u V.omega V.omega ∧
  (∀ n, V.mem n V.omega →
    V.sub (V.app a (V.app u n)) (V.app a (V.app u (V.succ n)))) ∧
  ∀ x, V.mem x S ↔ V.mem x X ∧ ∀ n, V.mem n V.omega → ¬V.mem x (V.app a (V.app u n))

theorem ProductClosed.list (std : StandardApp V) (cl : ProductClosed V X c S)
    (onto : V.Onto a V.omega c) : ∃ u, CloseList V X a u S := by
  obtain ⟨O,⟨p,mp,inc,un⟩,dif⟩ := cl
  obtain ⟨R,hr⟩ := V.relate V.omega V.omega (push a (V.env p))
    (fun z => V.app (z 2) (z 1) = V.app (z 3) (z 0)) (by solveTree11121 std)
  obtain ⟨u,mu,eu⟩ := select hr (fun i m => onto _ (mp.2 _ m).1)
  change ∀ i, V.mem i V.omega → V.app a (V.app u i) = V.app p i at eu
  refine ⟨u,mu,?_,?_⟩
  · intro n mn
    rw [eu _ mn,eu _ (V.laws.infinity.1.2 _ mn)]
    exact inc _ mn
  intro x
  rw [dif,un]
  exact and_congr_right' ⟨fun no i mi hit => no ⟨_,mi,eu _ mi ▸ hit⟩,
    fun no ⟨i,mi,hit⟩ => no _ mi ((eu _ mi).symm ▸ hit)⟩

end
end IU11121.Spectra.FreshRows
