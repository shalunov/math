import IU13BMountPolicyCodeTwinStock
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
variable (ps : Parser M δ W Prod Raw F EncName Pool Names Var namedδ Global Par Codes Free
    EL ER ML MR Mk Fl Fr Bdy Window)
variable (nd : ∀ m, M.mem m N ↔ ∃ t, M.mem t (M.app W δ) ∧ m = TwinKey.dict M EncName K t)
include ps nd

theorem Parser.twin_addr (kd : M.mem K (M.app W δ)) :
    let z := M.app EncName M.empty
    Pattern.Addr M Var N Global (fun _ _ => δ) (fun _ => False) ∧
    Pattern.Addr M Var N Global (fun m _ => M.app m z) (fun _ => False) ∧
    Pattern.Addr M Var N Global (fun _ _ => K) (fun _ => False) ∧
    ∀ m, M.mem m N → M.mem (M.app m z) (M.app W δ) := by
  let z := M.app EncName M.empty
  let o := M.app EncName M.one
  have a := ps.book.enc.2 _ M.laws.infinity.1.1
  have b := ps.book.enc.2 M.one (M.laws.infinity.1.2 _ M.laws.infinity.1.1)
  have sep := TwinKey.separate ps.book
  have val t (td : M.mem t (M.app W δ)) : M.app (TwinKey.dict M EncName K t) z = t :=
    map_at (TwinKey.graph sep kd td) (TwinKey.read.mpr (.inl ⟨rfl,rfl⟩))
  refine ⟨⟨namedδ,ps.book.globalNat,?_,fun j _ h => (ps.book.globalVar j h).elim⟩,
    ⟨z,a.1,?_,fun j _ h => (ps.book.privateVar _ _ a.2 j h).elim⟩,
    ⟨o,b.1,?_,fun j _ h => (ps.book.privateVar _ _ b.2 j h).elim⟩,?_⟩
  · intro m mn _ g _ x
    obtain ⟨t,_,rfl⟩ := (nd _).mp mn
    constructor
    · rintro (⟨i,h,_⟩|h|h)
      · exact (ps.book.globalVar i h).elim
      · rcases TwinKey.read.mp h with ⟨e,_⟩|⟨e,_⟩
        · exact (ps.book.privateGlobal _ _ a.2 e.symm).elim
        exact (ps.book.privateGlobal _ _ b.2 e.symm).elim
      exact ((ps.gl _ _).mp h).2
    exact fun e => .inr (.inr ((ps.gl _ _).mpr ⟨rfl,e⟩))
  · intro m mn _ g _ x
    obtain ⟨t,td,rfl⟩ := (nd _).mp mn
    change Rule5.Frame.Read M Var (TwinKey.dict M EncName K t) Global g z x ↔
      x = M.app (TwinKey.dict M EncName K t) z
    rw [val _ td]
    constructor
    · rintro (⟨i,h,_⟩|h|h)
      · exact (ps.book.privateVar _ _ a.2 i h).elim
      · exact (TwinKey.read.mp h).elim And.right (fun e => (sep e.1).elim)
      exact (ps.book.privateGlobal _ _ a.2 ((ps.gl _ _).mp h).1).elim
    exact fun e => .inr (.inl (TwinKey.read.mpr (.inl ⟨rfl,e⟩)))
  · intro m mn _ g _ x
    obtain ⟨t,_,rfl⟩ := (nd _).mp mn
    constructor
    · rintro (⟨i,h,_⟩|h|h)
      · exact (ps.book.privateVar _ _ b.2 i h).elim
      · exact (TwinKey.read.mp h).elim (fun e => (sep e.1.symm).elim) And.right
      exact (ps.book.privateGlobal _ _ b.2 ((ps.gl _ _).mp h).1).elim
    exact fun e => .inr (.inl (TwinKey.read.mpr (.inr ⟨rfl,e⟩)))
  intro m mn
  obtain ⟨t,td,rfl⟩ := (nd _).mp mn
  exact (val _ td).symm ▸ td
end NodeCode
end Policies
end Arena
end IU13B1.Neeman
