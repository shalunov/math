import IU11121RowsDeckRead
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

variable {p₄ : W.obj}

variable (row : RowRead pt K X b c g μ C E A h S U i p₄)
include row

theorem RowRead.some_stem {r : W.obj → Prop}
    (q : Question V X S Q₂)
    (cl : OnWindow V J H (fun z => ∃ s, Dom V.toSets (V.app (V.app h i) z) s ∧ Q₂ s z))
    (e : ∀ s, V.mem s S → ReadsAt pt (Q₂ s) (r (ι s))) :
    ReadsAt pt (fun z => ∃ s, Dom V.toSets (V.app (V.app h i) z) s ∧ Q₂ s z)
      (∃ s, Dom W.toSets p₄ s ∧ r s) := by
  obtain ⟨v,_,k⟩ := q
  let u := V.app h i
  have d : Question V X S (fun s z => Dom V.toSets (V.app u z) s ∧ V.atPair v s z) :=
    V.relate S X (push u (V.env v))
      (fun a => Dom V.toSets (V.app (a 2) (a 1)) (a 0) ∧ V.atPair (a 3) (a 0) (a 1))
      (by unfold Forcing.Dom;solveRead11121 row.ctx.std)
  have spec (z) (m : V.mem z H) :
      (∃ s, Dom V.toSets (V.app u z) s ∧ Q₂ s z) ↔
      ∃ s, V.mem s S ∧ Dom V.toSets (V.app u z) s ∧ V.atPair v s z := by
    have mz := row.ctx.sub _ m
    constructor
    · rintro ⟨s,⟨t,mt⟩,a⟩
      have ms := (row.tests.dom s).mpr ⟨t,(row.tests.deck i row.active).2.1 _ mz _ mt⟩
      exact ⟨s,ms,⟨t,mt⟩,(k s z ms mz).mpr a⟩
    exact fun ⟨s,ms,k',l⟩ => ⟨s,k',(k s z ms mz).mp l⟩
  refine (row.ctx.some (r₃:=fun s => Dom W.toSets p₄ (ι s) ∧ r (ι s))
    d (cl.congr spec) (fun s ms => (row.dom ms).and
      ((e s ms).congr (fun _ m => (k _ _ ms (row.ctx.sub _ m)).symm) Iff.rfl))).congr
    (fun _ m => (spec _ m).symm) ?_
  constructor
  · exact fun ⟨_,_,l⟩ => ⟨_,l⟩
  rintro ⟨s,m,d⟩
  obtain ⟨s,ms,rfl⟩ := row.nodes m
  exact ⟨s,ms,m,d⟩

theorem RowRead.level (mn : V.mem n V.omega) (mj : V.mem j V.omega) :
    ReadsAt pt (fun z => HasLevel V (V.app (V.app h i) z) (V.app (V.app A i) n) z j)
      (HasLevel W p₄ (ι (V.app (V.app A i) n)) H₁ (ι j)) := by
  let r := V.app h i
  let t := V.app (V.app A i) n
  refine row.some_stem ?_ (row.windows.level i row.active n mn j mj) ?_
  · exact V.relate S X (push j (push r (V.env t))) (fun e => Dom V.toSets (e 0) (e 2) ∧
      BitWalk V (V.app (e 3) (e 1)) (e 4) (e 1) (e 0))
      (by unfold Forcing.Dom;solveRead11121 row.ctx.std)
  intro s ms
  have eq : Dom V.toSets s j ↔ Dom W.toSets (ι s) (ι j) := by
    constructor
    · exact fun ⟨u,a⟩ => ⟨_,(pt.bc.edge _ _ _).mpr a⟩
    rintro ⟨_,m⟩
    obtain ⟨x,u,a,k,_⟩ := pt.bc.entry m
    obtain rfl := pt.bc.inject k
    exact ⟨u,a⟩
  exact ((ReadsAt.const pt _).congr (fun _ _ => Iff.rfl) eq).and (row.walk mn ms)

theorem RowRead.has_digit (mn : V.mem n V.omega) (ma : V.mem a U) :
    ReadsAt pt (fun z => HasDigit V (V.app (V.app h i) z) (V.app (V.app A i) n) z a)
      (HasDigit W p₄ (ι (V.app (V.app A i) n)) H₁ (ι a)) := by
  let r := V.app h i
  let t := V.app (V.app A i) n
  refine row.some_stem ?_ (row.windows.digit i row.active n mn a ma) ?_
  · exact V.relate S X (push a (push r (V.env t))) (fun e => V.mem (e 2) (e 0) ∧
      BitWalk V (V.app (e 3) (e 1)) (e 4) (e 1) (e 0))
      (by solveRead11121 row.ctx.std)
  intro s ms
  exact ((ReadsAt.const pt _).congr (fun _ _ => Iff.rfl) (pt.bc.mem a s).symm).and
    (row.walk mn ms)

end
end IU11121.Spectra.FreshRows
