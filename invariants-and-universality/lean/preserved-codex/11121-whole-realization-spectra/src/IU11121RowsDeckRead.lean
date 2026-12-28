import IU11121RowsCellRead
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

structure RowRead (pt : WindowPoint V W ι J H H₁)
    (K X b c g μ C E A h S U i : V.obj) (p : W.obj) : Prop where
  ctx : ReadContext pt X b c g μ
  tests : WalkTests V K J X b C E A h S U
  windows : TrialWindows V J H C E A h S U
  active : V.mem i E
  sub : W.sub p (ι C)
  read : ∀ a, V.mem a C →
    ReadsAt pt (fun z => V.mem a (V.app (V.app h i) z)) (W.mem (ι a) p)

variable (row : RowRead pt K X b c g μ C E A h S U i p₄)
include row

theorem RowRead.walk (mn : V.mem n V.omega) (ms : V.mem s S) :
    ReadsAt pt (fun z => BitWalk V (V.app (V.app h i) z) (V.app (V.app A i) n) z s)
      (BitWalk W p₄ (ι (V.app (V.app A i) n)) H₁ (ι s)) := by
  let t := V.app (V.app A i) n
  let r := V.app h i
  have q : Question V X C (fun a z => V.mem a (V.app r z) → CellWalk V a t s z) :=
    V.relate C X (push r (push t (V.env s)))
      (fun e => V.mem (e 0) (V.app (e 2) (e 1)) → CellWalk V (e 0) (e 3) (e 4) (e 1))
      (by solveRead11121 row.ctx.std)
  have spec (z) (m : V.mem z H) := bit_by_cell (t:=t) (z:=z) (s:=s)
    ((row.tests.deck i row.active).2.1 _ (row.ctx.sub _ m))
  have w := (row.windows.walk i row.active n mn s ms).congr spec
  refine (row.ctx.all (r₃:=fun a => W.mem (ι a) p₄ → CellWalk W (ι a) (ι t) (ι s) H₁)
    q w (fun a ma => (row.read a ma).imp
      (row.ctx.cell (row.tests.row _ row.active _ mn) (row.windows.cell _ row.active _ mn _ ma _ ms)))).congr
    (fun _ m => (spec _ m).symm) ?_
  rw [bit_by_cell row.sub]
  constructor
  · intro y x mx
    obtain ⟨a,ma,rfl⟩ := (pt.bc.members _ _).mp mx
    exact y a ma
  exact fun y a ma => y _ ((pt.bc.mem _ _).mpr ma)

theorem RowRead.dom (ms : V.mem s S) :
    ReadsAt pt (fun z => Dom V.toSets (V.app (V.app h i) z) s) (Dom W.toSets p₄ (ι s)) := by
  let r := V.app h i
  have q : Question V X C (fun a z => (∃ u, a = V.ordered s u) ∧ V.mem a (V.app r z)) :=
    V.relate C X (push s (V.env r))
      (fun e => (∃ u, e 0 = V.ordered (e 2) u) ∧ V.mem (e 0) (V.app (e 3) (e 1)))
      (by solveRead11121 row.ctx.std)
  have spec (z) (m : V.mem z H) : Dom V.toSets (V.app r z) s ↔
      ∃ a, V.mem a C ∧ (∃ u, a = V.ordered s u) ∧ V.mem a (V.app r z) := by
    constructor
    · rintro ⟨u,e⟩
      exact ⟨_,(row.tests.deck _ row.active).2.1 _ (row.ctx.sub _ m) _ e,⟨u,rfl⟩,e⟩
    rintro ⟨_,_,⟨u,rfl⟩,e⟩
    exact ⟨u,e⟩
  have w := (row.windows.dom _ row.active _ ms).congr spec
  refine (row.ctx.some (r₃:=fun a => (∃ u, a = V.ordered s u) ∧ W.mem (ι a) p₄)
    q w (fun a ma => (ReadsAt.const pt _).and (row.read a ma))).congr
    (fun _ m => (spec _ m).symm) ?_
  constructor
  · rintro ⟨_,_,⟨u,rfl⟩,e⟩
    rw [pt.bc.ordered] at e
    exact ⟨_,e⟩
  rintro ⟨u,e⟩
  obtain ⟨a,ma,eq⟩ := (pt.bc.members _ _).mp (row.sub _ e)
  obtain ⟨x,v,ea,ex,_⟩ := pt.bc.unpair eq
  obtain rfl := pt.bc.inject ex
  exact ⟨a,ma,⟨v,ea⟩,eq.symm ▸ e⟩

theorem RowRead.nodes {a : W.obj} (d : Dom W.toSets p₄ a) :
    ∃ s, V.mem s S ∧ ι s = a := by
  obtain ⟨v,m⟩ := d
  obtain ⟨s,u,e,eq,_⟩ := pt.bc.entry (show W.atPair (ι C) a v from row.sub _ m)
  exact ⟨s,(row.tests.dom _).mpr ⟨u,e⟩,eq⟩

end
end IU11121.Spectra.FreshRows
