import IU11121RowsFieldRoster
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

open IU11122 (obs_congr obs_const obs_and obs_or obs_not obs_all obs_some obs_imp)

variable {P₀ Q₁ : V.obj → Prop} {Q₂ Q₃ : V.obj → V.obj → Prop}
variable {p₃ q₃ : Prop} {r₃ : V.obj → Prop}
variable {pt : WindowPoint V W ι J H H₁}

variable {G₃ D₃ : W.obj}

variable {Z' b' c' g' μ' O₁ : W.obj}

theorem BaseChange.local_patch (bc : BaseChange V W ι)
    (law : Data V J X b c g μ) (law' : Data W (ι J) Z' b' c' g' μ')
    (mx : V.mem x X) (m : W.mem A₁ c') (hit : W.mem (ι x) A₁) :
    ∃ U, V.mem U c ∧ V.mem x U ∧ W.sub (ι U) A₁ := by
  obtain ⟨_,L,fin,ctl⟩ := (law'.led.1 _).mp m
  obtain ⟨K,sub,rfl⟩ := bc.finite_sub fin.1 fin.2
  have fk : FiniteSubset V.toSets K J := ⟨sub,bc.reflect_finite fin.2⟩
  obtain ⟨U,nb⟩ := neighborhood V X (V.singleton x) K
  have sz : V.sub (V.singleton x) X := fun _ z => ((singleton_iff V.laws _ _).mp z).symm ▸ mx
  have mu := nb.field law sz fk
  have ux := law.sub (law.field mu)
  refine ⟨U,mu,(nb.control sz).1 _ ((singleton_iff V.laws _ _).mpr rfl),?_⟩
  intro t mt
  obtain ⟨y,my,rfl⟩ := (bc.members _ _).mp mt
  obtain ⟨w,mw,e⟩ := (nb.read law.alg.1 sz sub (ux _ my)).mp my
  obtain rfl := (singleton_iff V.laws _ _).mp mw
  have lift := bc.bit_space law.alg.1 law'.alg.1 (show V.sub X X from fun _ k => k)
  refine (ctrl_app law'.alg.1 fin.1 ctl (lift _ ((bc.mem _ _).mpr mx))
    (lift _ ((bc.mem _ _).mpr (ux _ my))) ?_).mp hit
  intro i mi
  obtain ⟨i,mi',rfl⟩ := (bc.members _ _).mp mi
  rw [bc.app ((law.alg.1 _).mp mx) (sub _ mi'),bc.app ((law.alg.1 _).mp (ux _ my)) (sub _ mi'),
    e _ mi']

theorem BaseChange.unit (bc : BaseChange V W ι) (u : IU11121.UnitOne V.toSets a)
    (u' : IU11121.UnitOne W.toSets A₁) : ι a = A₁ := by
  have one : ι V.one = W.one := by
    change ι (V.succ V.empty) = W.succ W.empty
    rw [bc.succ,bc.empty]
  have eq (q) (m : IU11121.PosRat V.toSets q) :
      IU11121.RatLT W.toSets (ι q) (W.ordered W.one W.one) ↔
        IU11121.RatLT V.toSets q (V.ordered V.one V.one) := by
    rw [← one,← bc.ordered]
    exact bc.rational_lt m (IU11122.upper_one V)
  apply W.laws.ext
  intro z
  rw [bc.members,u']
  constructor
  · rintro ⟨q,m,rfl⟩
    obtain ⟨pq,lt⟩ := (u _).mp m
    exact ⟨bc.rational pq,(eq _ pq).mpr lt⟩
  rintro ⟨pz,lt⟩
  obtain ⟨q,pq,rfl⟩ := bc.rational_down pz
  exact ⟨q,(u _).mpr ⟨pq,(eq _ pq).mp lt⟩,rfl⟩

theorem gap_in_open (bc : BaseChange V W ι)
    (law : Data V J X b c g μ) (law' : Data W (ι J) Z' b' c' g' μ')
    (m : W.mem O₁ b') (dif : Diff W.toSets Z' O₁ A₁)
    (pos : IU11121.Positive W.toSets b' μ' A₁) :
    ∃ q, V.mem q (V.app μ X) ∧ ¬W.mem (ι q) (W.app μ' O₁) := by
  have eq : A₁ = omitE W Z' O₁ := W.laws.ext _ _ fun _ => (dif _).trans (onO _ _ _ _).symm
  have ne : W.app μ' O₁ ≠ W.app μ' Z' :=
    fun e => pos.2 (by rw [eq];exact (complement_zero_iff law'.probability m).mpr e)
  by_contra miss
  apply ne
  apply sub_eq (V:=W) (law'.mono m law'.probability.1.2.1 (law'.sub m))
  rw [← bc.unit law.full law'.full]
  intro z mz
  obtain ⟨q,mq,rfl⟩ := (bc.members _ _).mp mz
  exact Classical.byContradiction fun k => miss ⟨q,mq,k⟩

end
end IU11121.Spectra.FreshRows
