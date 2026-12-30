import IU13BMountNearDuoSheetReaderGroundPair
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


namespace Near
variable {Small Low Ω Zero One Two Three Four Five Six Seven Var namedδ Raw EncName Vt : M.obj}
namespace Branch

namespace Duo
open Rule5.Frame Rule5.Frame.Uniform
variable {W₀ z₀ z₁ k₀ b₀ : M.obj}
namespace Sheet
variable {Catalog Table : M.obj}
namespace Reader
variable {H I Y J W' O E₀ I₀ flag want : M.obj}
variable {r₂ : Loom.GStarRound M}

def AtSource (p₀ : Policy e₁ Clock νH) (Γ Catalog P n k s t w ξ : M.obj) :=
  M.mem M.omega ξ ∧ ∃ μ V, StageRoom M δ θ μ V P ∧
  ((n = M.empty ∧ P = M.app V μ ∧ ∃ d x g h, ∃ r : Loom.GStarRound M,
    Turn p₀ (origin M) r ∧ r.n = M.empty ∧ r.k = k ∧ r.s = s ∧ r.t = t ∧
    ReadyReply e₁ νH k M.empty s t r.u d x ξ w g h) ∨
  (n ≠ M.empty ∧ ∃ f d u R L H i x y,
    Returns e₁ d u R (M.app V μ) P f L ∧
    M.Map H k (M.app f Γ) ∧ M.mem (M.ordered (M.ordered s t) H) (M.app f Tree) ∧
    Returned e₁ f Catalog k s t H i x y ξ w))

def Archived (p₀ : Policy e₁ Clock νH) (Γ Catalog X f h₀ n i : M.obj) :=
  ∀ j, M.mem j n → ∃ r : Loom.GStarRound M,
    Tabled e₁ f (M.app (M.app f p₀.book.Tape) h₀) (M.app (M.app f W) i) j r ∧
    ∃ ξ P β C B, MarkedReply e₁ r.k r.w ξ ∧ AtSource p₀ Γ Catalog P j r.k r.s r.t r.w ξ ∧
      CommonCut M δ i P X ξ β C B

theorem archive_start
    (stage : Staged e₁ U α ρ d T j f μ V P' f' τ w r₁)
    (turn : Turn p₀ (origin M) r₁) (start : r₁.n = M.empty)
    (reg : Inaccessible M ρ) (tz : M.mem τ z) (zi : Inaccessible M z)
    (zr : M.mem z ρ) (zd : M.mem z δ)
    (prepared : ReadyReply e₁ νH r₁.k M.empty r₁.s r₁.t r₁.u d x τ w g h)
    (now : Tracked p₀ I₀ E₀ d r₁.u R μ V P' f' y r₂ k₀)
    (ans : Following p₀ I₀ E₀ (origin M) r₁ f' P' d τ w flag want b y r₂ k₀) :
    Archived p₀ Γ Catalog P' f' y r₂.n k₀ := by
  obtain ⟨C,B,cut⟩ := initial_cut stage reg tz zi zr zd ans.growth.ordinal ans.growth.older
  have room := original_room a₁.inc now.room.cm now.room.lev now.room.above now.room.dm
  intro i hi
  obtain ⟨r,slot,ξ,_,marked⟩ := now.records _ hi
  rw [ans.growth.step.date] at hi
  rcases (M.mem_succ _ _).mp hi with old|last
  · rw [start] at old
    exact (M.laws.empty_spec _ old).elim
  subst i
  have eq := unique_slot (r₃ := NativeGstar.withRaw (shiftAnswer M f' r₁ w) b)
    now.valid.toSitting slot.saved ans.growth.step.prior.last
  subst r
  have de := (map_at e₁.dm marked.dom).symm.trans (map_at e₁.dm prepared.1.dom)
  subst ξ
  exact ⟨_,slot,τ,_,z,C,B,marked,⟨prepared.1.inc.2.1,μ,V,room,.inl ⟨start,rfl,d,x,g,h,r₁,turn,start,rfl,rfl,rfl,prepared⟩⟩,cut⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
