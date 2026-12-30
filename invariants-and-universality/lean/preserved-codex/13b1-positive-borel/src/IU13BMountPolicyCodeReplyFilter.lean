import IU13BMountPolicyCodeSelectedRow
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000

open IU13B1.RankClock IU13B1.RankClock.Rule5.Frame IU13B1.RankClock.Rule5.Frame.Uniform
namespace NodeCode
variable {Prod Raw Idx Window Free Nm Var Global q α β key : M.obj}

open Rule5.HistoryMark Rule5.Scope
variable {EncName Pool Names namedδ Par Codes FF EL ER ML MR Mk Fl Fr Bdy Sats Tower θ Sat mark : M.obj}

variable {νL : M.obj}

variable {Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par}

variable (e : Equipped a₀ Tree Subtype High Cap)

variable {η bank : M.obj}

/-- A check on responses selected by our policy. This is additional data
for a chosen move, not a change to the legality relation of G*. -/
def CopyTest (M : ZFCModel.{0}) (Ω Rank Sats Lang Payload δ w α g q n : M.obj) :=
  ∃ η args σ f U S C B, (M.mem η α ∨ η = α) ∧ M.mem δ η ∧
    M.atPair Rank η U ∧ M.atPair Sats η S ∧ M.atPair Lang w C ∧ M.atPair Payload w B ∧
    M.Map args n U ∧ M.Map f Ω U ∧ M.Map σ n n ∧
    (∀ i j x, M.mem i n → M.mem j n → M.atPair σ i x → M.atPair σ j x → i = j) ∧
    (∀ y, M.mem y n → ∃ i, M.mem i n ∧ M.atPair σ i y) ∧
    (∀ i x, M.mem i q → M.atPair g i x → M.atPair args i x) ∧
    (∀ i j x, M.mem i n → M.atPair σ i j → M.atPair args j x → M.atPair f i x) ∧
    ∀ p, M.mem p B ↔ M.mem p C ∧ M.atPair S p f

def Repeats (M : ZFCModel.{0}) (Ω Rank Sats Lang Payload δ θ Arity w u : M.obj) :=
  ∀ k q n α β U S C B g, M.mem k Ω → q = M.succ k → n = M.succ q →
    M.atPair Arity u n → M.mem α θ → M.mem δ α → β = M.succ α →
    M.atPair Rank β U → M.atPair Sats β S → M.atPair Lang u C → M.atPair Payload u B →
    M.Map g Ω U → (∀ p, M.mem p B ↔ M.mem p C ∧ M.atPair S p g) →
      CopyTest M Ω Rank Sats Lang Payload δ w α g q n

theorem Equipped.repetition_table : ∃ R, M.Rel e.atoms.types e.atoms.types R
    (Repeats M M.omega Tower a₀.sats e.lang e.payload δ θ e.atoms.arity) := by
  exact M.relate e.atoms.types e.atoms.types
    (push M.omega (push Tower (push a₀.sats (push e.lang (push e.payload
      (push δ (push θ (M.env e.atoms.arity))))))))
    (fun s => Repeats M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 0) (s 1))
    (by unfold Repeats CopyTest; sets16410)

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
