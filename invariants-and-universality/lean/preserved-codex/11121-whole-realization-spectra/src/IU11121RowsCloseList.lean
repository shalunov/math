import IU11121RowsRosterChain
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

theorem list_set (std : StandardApp V) (X a u : V.obj)
    (mu : V.Map u V.omega V.omega)
    (inc : ∀ n, V.mem n V.omega → V.sub (V.app a (V.app u n)) (V.app a (V.app u (V.succ n)))) :
    ∃ S, CloseList V X a u S := by
  obtain ⟨S,h⟩ := V.cut X (push a (V.env u))
    (fun z => ∀ n, V.mem n V.omega → ¬ V.mem (z 0) (V.app (z 1) (V.app (z 2) n)))
    (by solveTree11121 std)
  exact ⟨S,mu,inc,h⟩

theorem CloseList.opened (cl : CloseList V X a u S) (law : Data V J X b c g μ)
    (ma : V.Map a V.omega c) :
    ∃ O p, V.Map p V.omega c ∧ Inc V.toSets p ∧ UnionSeq V.toSets p O ∧ Diff V.toSets X O S ∧
      ∀ n, V.mem n V.omega → V.app p n = V.app a (V.app u n) := by
  obtain ⟨p,mp,ep⟩ := IU11122.compose_internal cl.1 ma
  obtain ⟨O,dif⟩ := difference V.laws X S
  refine ⟨O,p,mp,?_,?_,?_,ep⟩
  · intro n mn
    rw [ep _ mn,ep _ (V.laws.infinity.1.2 _ mn)]
    exact cl.2.1 _ mn
  · intro x
    rw [dif,cl.2.2]
    constructor
    · rintro ⟨mx,no⟩
      by_contra miss
      exact no ⟨mx,fun n mn hit => miss ⟨n,mn,(ep _ mn).symm ▸ hit⟩⟩
    rintro ⟨n,mn,hit⟩
    exact ⟨law.sub (law.field (mp.2 _ mn).1) _ hit,fun m => m.2 _ mn (ep _ mn ▸ hit)⟩
  intro x
  rw [dif,cl.2.2]
  exact ⟨fun h => ⟨h.1,fun k => k.2 h⟩,fun k => Classical.byContradiction fun no => k.2 ⟨k.1,no⟩⟩

theorem CloseList.closed (cl : CloseList V X a u S) (law : Data V J X b c g μ)
    (ma : V.Map a V.omega c) : ProductClosed V X c S ∧ V.mem S b := by
  obtain ⟨O,p,mp,inc,un,dif,_⟩ := cl.opened law ma
  have op : Opens V c O := ⟨p,mp,inc,un⟩
  exact ⟨⟨O,op,dif⟩,law.diff law.alg.2.1.2.1 (law.open_event op) dif⟩

theorem CloseList.contains (cl : CloseList V X a u S)
    (h : BaseChange V W ι) (ag : AgreesField V W ι X a a') (sp : Space V J X)
    (sp' : Space W (ι J) Z') (ds : CloseList W Z' a' (ι u) A₁) (mx : V.mem x X) :
    W.mem (ι x) A₁ ↔ V.mem x S := by
  rw [cl.2.2,ds.2.2]
  constructor
  · rintro ⟨_,no⟩
    refine ⟨mx,fun n mn hit => no _ ((h.nat _).mpr mn) ?_⟩
    rw [h.app cl.1 mn,ag _ (cl.1.2 _ mn).1 _ mx]
    exact hit
  rintro ⟨_,no⟩
  refine ⟨h.bit_space sp sp' (show V.sub X X from fun _ m => m) _ ((h.mem _ _).mpr mx),?_⟩
  intro j mj
  obtain ⟨n,mn,rfl⟩ := h.naturals mj
  rw [h.app cl.1 mn,ag _ (cl.1.2 _ mn).1 _ mx]
  exact no _ mn

end
end IU11121.Spectra.FreshRows
