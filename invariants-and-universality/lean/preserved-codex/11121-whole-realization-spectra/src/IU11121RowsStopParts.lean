import IU11121RowsStopTable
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

variable {Z' b' c' g' μ' : W.obj}

theorem stop_part_bound (std : StandardApp V) (P : Data V J Z b c g μ) (az : V.sub A Z)
    (fin : FiniteSubset V.toSets K J) (ctl : Controls V Z A K) (pf : PrefixSet V I h)
    (pr : V.Product T F X) (sf : Space V K F) (st : V.sub T F)
    (pa : 0 < α) (pb : 0 < β) (mu : V.mem u F) (sx : V.sub S X)
    (sw : ∀ a, V.mem a S → ∃ v, V.mem v F ∧ StopSwap V J Z μ K I h A (frac α β) a u v) :
    number V S * β ≤ α * number V F := by
  by_cases zero : S = V.empty
  · rw [zero,number_zero,zero_mul]
    exact ProductSpace.N.nonneg _
  have ff := finite_space fin.2 sf
  have fs := fin_sub (finite_prod (fin_sub ff st) ff pr) sx
  obtain ⟨y,ym,py⟩ := pad fin.1 ((sf _).mp mu)
  have my := (P.alg.1 _).mpr ym
  have uy := (graph_sub ((sf _).mp mu) ym fin.1).mpr (fun _ m => (py _ (fin.1 _ m)).1 m)
  obtain ⟨a,ma⟩ := inhabited_of_ne zero
  obtain ⟨v,mv,sa⟩ := sw a ma
  obtain ⟨i,first,_⟩ := sa.read std P.alg.1 az fin.1 ctl pf (sx _ ma) pr sf st mu mv my uy
  obtain ⟨B,fb⟩ := frozen std J Z (V.app h i) y A
  obtain ⟨D,td⟩ := tabulate V K B
  have le := (number_le fs (table_small fin.2 td)).mp
    (stop_injection std P.alg.1 az fin.1 ctl pf pr sf st mu my uy first fb td sx sw)
  obtain ⟨bz,bc⟩ := fb.control P.alg.1 my az fin.1 ctl
  have mb := (P.led.1 _).mpr ⟨bz,K,fin,bc⟩
  have wt := value P.alg.1 P.led bz fin bc td sf
  rw [← P.same mb] at wt
  refine (mul_le_mul_of_nonneg_right le pb.le).trans (le_of_not_gt ?_)
  intro lt
  exact (fb.alarm.mp first.2.1) ((wt _).mpr
    ⟨positive pa pb,(frac_lt pb (space_pos fin.2 sf)).mpr lt⟩)

theorem part_sum_bound (mf : V.Map f X F) (fx : FiniteSet V X) (ff : FiniteSet V F)
    (bound : ∀ u S, V.mem u F → CountPart V f u S → number V S * β ≤ α) :
    number V X * β ≤ number V F * α := by
  let part (u : V.obj) := (part_exists mf u).choose
  have tally : Tally V F (fun i => number V (part i)) (number V X) := by
    refine ⟨X,f,fx,mf,rfl,?_⟩
    intro i S _ hs
    exact congrArg (number V) (part_unique hs (part_exists mf i).choose_spec)
  exact tally_le (tally_scale tally β) (tally_const ff α)
    (fun i mi => bound _ _ mi (part_exists mf i).choose_spec)

end
end IU11121.Spectra.FreshRows
