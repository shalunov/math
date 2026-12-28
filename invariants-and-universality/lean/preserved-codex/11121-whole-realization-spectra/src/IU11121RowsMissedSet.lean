import IU11121RowsCoverLanguage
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

theorem covered_pair (mp : V.Map p V.omega c) (inc : Inc V.toSets p)
    (mi : V.mem i V.omega) (mj : V.mem j V.omega)
    (l : V.sub a (V.app p i)) (r : V.sub b (V.app p j))
    (cup : UnionOf V.toSets a b d) :
    ∃ n, V.mem n V.omega ∧ V.sub d (V.app p n) := by
  rcases V.omega_ord.2.2 _ _ mi mj with rfl|ij|ji
  · exact ⟨_,mj,fun _ k => ((cup _).mp k).elim (l _) (r _)⟩
  · exact ⟨_,mj,fun _ k => ((cup _).mp k).elim
      (fun h => inc_all mp inc mj ij _ (l _ h)) (r _)⟩
  exact ⟨_,mi,fun _ k => ((cup _).mp k).elim (l _)
    (fun h => inc_all mp inc mi ji _ (r _ h))⟩

theorem BaseChange.missed (bc : BaseChange V W ι) (std : StandardApp V) (st : StandardApp W)
    (law : Data V J X b c g μ) (law' : Data W (ι J) Z' b' c' g' μ')
    (mh : V.Map h V.omega c) (oh : V.Onto h V.omega c)
    (pos : IU11121.Positive W.toSets b' μ' A₁)
    (miss : ∀ x, V.mem x X → V.mem x H → ¬W.mem (ι x) A₁) :
    ∃ q, V.mem q (V.app μ X) ∧ ∃ t, RosterCover W (ι X) (ι H) (ι h) (ι μ) (ι q) t := by
  obtain ⟨C,⟨O,op,dif⟩,sub,pc⟩ := compact_part law' pos
  have mo := law'.open_event op
  obtain ⟨q,mq,gap⟩ := gap_in_open bc law law' mo dif pc
  obtain ⟨p,mp,inc,un⟩ := op
  obtain ⟨t,cut⟩ := W.cut W.omega (push W.omega (push (ι h) (W.env p)))
    (fun e => ∃ n, W.mem n (e 1) ∧ W.sub (W.app (e 2) (e 0)) (W.app (e 3) n))
    (by solveTree11121 st)
  have read (i) (mi : V.mem i V.omega) :
      W.mem (ι i) t ↔ ∃ n, W.mem n W.omega ∧ W.sub (ι (V.app h i)) (W.app p n) := by
    refine (cut _).trans ((and_iff_right ((bc.nat _).mpr mi)).trans ?_)
    change (∃ n, W.mem n W.omega ∧ W.sub (W.app (ι h) (ι i)) (W.app p n)) ↔ _
    rw [bc.app mh mi]
  refine ⟨q,mq,t,(bc.roster std st).mpr ⟨⟨?_,?_⟩,?_⟩⟩
  · intro i mi hi val
    obtain ⟨n,mn,u⟩ := (read i mi).mp hi
    have mass := bc.local_lower law law' (law.field (mh.2 _ mi).1) (mp.2 _ mn).1 u
    have subO : W.sub (W.app p n) O := fun _ k => (un _).mpr ⟨n,mn,k⟩
    exact gap (law'.mono (law'.field (mp.2 _ mn).1) mo subO _
      (mass _ ((bc.mem _ _).mpr val)))
  · intro i j k mi mj mk cup ai aj
    obtain ⟨n,mn,u⟩ := (read i mi).mp ai
    obtain ⟨m,mm,v⟩ := (read j mj).mp aj
    exact (read k mk).mpr (covered_pair mp inc mn mm u v (bc.union.mpr cup))
  intro x mx hx
  have lift := bc.bit_space law.alg.1 law'.alg.1 (show V.sub X X from fun _ k => k)
  have ox : W.mem (ι x) O := Classical.byContradiction fun no => miss _ mx hx
    (sub _ ((dif _).mpr ⟨lift _ ((bc.mem _ _).mpr mx),no⟩))
  obtain ⟨n,mn,k⟩ := (un _).mp ox
  obtain ⟨U,mu,hit,l⟩ := bc.local_patch law law' mx (mp.2 _ mn).1 k
  obtain ⟨i,mi,rfl⟩ := oh _ mu
  exact ⟨i,mi,(read _ mi).mpr ⟨n,mn,l⟩,hit⟩

end
end IU11121.Spectra.FreshRows
