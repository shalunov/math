import IU11121RowsAnswer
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

theorem valued_name (P : Presentation O) (g : Generic O G₀) (x : V.obj) :
    Valued (extension P g) (filterObj P g) (check P g x) (g.name x) := by
  let M := extension P g
  have lv : M.toSets.Val (filterObj P g) (check P g x) (g.name x) := literal_val P g x
  obtain ⟨d,v,r,td,mx,mv,ev,read⟩ := lv
  change M.Map v d r at mv
  refine ⟨v,?_,ev ▸ (mv.2 _ mx).2⟩
  intro a b ab
  have ma := (pair_domain mv ab).1
  obtain rfl := map_at mv ab
  constructor
  · intro u p e h
    have mu := (parts_in_hull (V:=M) td (td _ ma _ e)).1
    exact ⟨_,(read _ ma _).mpr ⟨u,p,mu,h,e,rfl⟩,(mv.2 _ mu).2⟩
  intro z mz
  obtain ⟨u,p,mu,m,e,rfl⟩ := (read _ ma _).mp mz
  exact ⟨u,p,e,m,(mv.2 _ mu).2⟩

theorem UniversalCode.valuedC (G x y : ℕ) :
    UniversalCode (fun M s => Valued M (s G) (s x) (s y)) := by
  unfold Valued ValuationTable
  univTree11121

def ChoiceMove (R₁ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → M.obj → Prop)
    (M : ZFCModel.{0}) (G Y e p q w : M.obj) :=
  M.atPair e q p ∧
    ((∃ r t, M.atPair e r p ∧ R₁ M G Y p r t) → R₁ M G Y p q w)

def MoveAnswer (R₁ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → M.obj → Prop)
    (M : ZFCModel.{0}) (G X q w : M.obj) :=
  ∃ a b Y e p, X = M.ordered a (M.ordered b Y) ∧ Valued M G a e ∧ Valued M G b p ∧
    ChoiceMove R₁ M G Y e p q w

def MoveSyntax (R₁ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → M.obj → Prop) :=
  ∀ G Y p q w : ℕ, UniversalCode (fun M s => R₁ M (s G) (s Y) (s p) (s q) (s w))

theorem move_answer_code (syntax₁ : MoveSyntax R₁) : ∃ φ, AnswerCode (MoveAnswer R₁) φ := by
  have c : UniversalCode (fun M s => MoveAnswer R₁ M (s 3) (s 2) (s 1) (s 0)) := by
    unfold MoveAnswer ChoiceMove
    unfold MoveSyntax at syntax₁
    repeat' first | apply UniversalCode.valuedC | apply syntax₁ | apply UniversalCode.both |
      apply UniversalCode.imp | apply UniversalCode.some | apply UniversalCode.eqT | apply UniversalCode.index | apply UniversalCode.opair | apply UniversalCode.entry
  exact c

theorem move_answer_iff (P : Presentation O) (g : Generic O G₀) (x y : g.Domain) :
    MoveAnswer R₁ (extension P g) (filterObj P g) (check P g (V.ordered e (V.ordered p Y))) x y ↔
      ChoiceMove R₁ (extension P g) (filterObj P g) (check P g Y) (g.name e) (g.name p) x y := by
  have bc := ground_change P g
  rw [bc.ordered,bc.ordered]
  constructor
  · rintro ⟨a,b,A,u,v,z,ve,vp,h⟩
    obtain ⟨rfl,z'⟩ := ordered_inj (M:=extension P g) z
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=extension P g) z'
    rw [← ve.unique (valued_name P g e),← vp.unique (valued_name P g p)]
    exact h
  exact fun m => ⟨_,_,_,_,_,rfl,valued_name P g e,valued_name P g p,m⟩

end
end IU11121.Spectra.FreshRows
