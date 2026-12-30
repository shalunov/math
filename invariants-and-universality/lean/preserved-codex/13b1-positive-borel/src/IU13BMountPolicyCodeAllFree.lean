import IU13BMountPolicyCodePositionedGames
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

variable {e : Equipped a₀ Tree Subtype High Cap}

variable {Worlds νH τ ξ ψ : M.obj}

open Rule5.Scope
variable {PS PR B' D' : M.obj}

variable {C₀ Low Small t₃ t₄ t₅ t₆ t₇ : M.obj}

open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll

variable {Signed Lq v : M.obj}

variable {i₀ α₀ K₀ R' Y' j₀ E' F' H' l₀ r' : M.obj}

variable {ρ i' a'₀ r₀ f₀ t₀ T' G' Y₀ U' j' : M.obj}

variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) Par}
variable {e₁ : Equipped a₁ Tree Subtype High Cap}
variable (reg : Regional M δ W (M.app Tower θ) P d ρ f)

variable {μ f' z₀ P' : M.obj}

variable {r₁ : GStarRound M}

def PrefixWithin (M : ZFCModel.{0}) (X F q u x : M.obj) :=
  ∀ p, M.mem p X → (M.mem p x ↔ M.mem p u ∧ ∀ i, M.mem i X → graphIn M X F p i → M.mem i q)

theorem prefixWithin_iff (tr : M.isTrans X) (fx : M.mem F X) (_qx : M.mem q X)
    (ux : M.mem u X) (xx : M.mem x X) :
    PrefixWithin M X F q u x ↔
      ∀ p, M.mem p x ↔ M.mem p u ∧ Rule5FreeInPrefix M F p q := by
  have free p (px : M.mem p X) :
      (∀ i, M.mem i X → graphIn M X F p i → M.mem i q) ↔ Rule5FreeInPrefix M F p q := by
    constructor
    · intro h i g
      have ix := (ordered_parts tr (tr _ fx _ g)).2
      exact h i ix ((graphIn_iff tr fx px ix).mpr g)
    exact fun h i ix g => h _ ((graphIn_iff tr fx px ix).mp g)
  constructor
  · intro h p
    have he px := (h p px).trans (and_congr Iff.rfl (free p px))
    exact ⟨fun v => (he (tr _ xx _ v)).mp v,fun v => (he (tr _ ux _ v.1)).mpr v⟩
  intro h p px
  exact (h p).trans (and_congr Iff.rfl (free p px).symm)

theorem all_free (el : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (fx : M.mem F X) (qx : M.mem q X) (ux : M.mem u X) (xx : M.mem x X)
    (cut : ∀ p, M.mem p x ↔ M.mem p u ∧ Rule5FreeInPrefix M F p q) :
    ∀ p, M.mem p (M.app j x) ↔ M.mem p (M.app j u) ∧ Rule5FreeInPrefix M (M.app j F) p (M.app j q) := by
  have test : Adm M (fun N s => PrefixWithin M N (s 2) (s 3) (s 4) (s 5)) :=
    ((Emb.member M 0 5).iff ((Emb.member M 0 4).and
      (((graphIn_adm_wide M 9 2 0 1 (by decide) (by decide) (by decide)).imp
        (Emb.member M 1 3)).all 1))).all 0
  let row := fun i : Nat => if i = 2 then F else if i = 3 then q else u
  have mem i (_ : i < 5) : M.mem (row i) X := by
    unfold row
    split
    · exact fx
    split <;> assumption
  have eq : PrefixWithin M X F q u x ↔
      PrefixWithin M Y (M.app j F) (M.app j q) (M.app j u) (M.app j x) :=
    elementary_transfer_parameters el test 5 row xx mem
  exact (prefixWithin_iff ty (el.1.2 _ fx).1 (el.1.2 _ qx).1 (el.1.2 _ ux).1
    (el.1.2 _ xx).1).mp (eq.mp ((prefixWithin_iff tx fx qx ux xx).mpr cut))

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
