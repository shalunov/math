import IU13BMountPolicyCodeShiftedDcp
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

def Plug (M : ZFCModel.{0}) (c z K w : M.obj) := code M c z (M.ordered K w)

def Column (M : ZFCModel.{0}) (T c z K y R : M.obj) :=
  ∀ w, M.mem w R ↔ M.mem w T ∧ M.mem (Plug M c z K w) y

theorem make_column (M : ZFCModel.{0}) (T c z K y : M.obj) :
    ∃ R, Column M T c z K y R := by
  obtain ⟨R,cut⟩ := M.cut T (push c (push z (push K (M.env y))))
    (fun v => ∃ k d m p, k = M.ordered (v 3) (v 0) ∧ d = M.ordered (v 2) k ∧
      m = M.pair d d ∧ p = M.ordered (v 1) m ∧ M.mem p (v 4)) (by sets16410)
  refine ⟨R,fun v => (cut _).trans (and_congr Iff.rfl ?_)⟩
  constructor
  · rintro ⟨k,d,m,p,rfl,rfl,rfl,rfl,a⟩
    exact a
  exact fun a => ⟨_,_,_,_,rfl,rfl,rfl,rfl,a⟩

def ColumnIn (M : ZFCModel.{0}) (X T c z K y R : M.obj) :=
  ∀ w, M.mem w X → (M.mem w R ↔ M.mem w T ∧
    ∃ k, M.mem k X ∧ ∃ d, M.mem d X ∧ ∃ m, M.mem m X ∧ ∃ p, M.mem p X ∧
    OrderedIn M X k K w ∧ OrderedIn M X d z k ∧ IsPair M X d d m ∧
    OrderedIn M X p c m ∧ M.mem p y)

theorem columnIn_iff (tr : M.isTrans X) (tx : M.mem T X) (cx : M.mem c X)
    (zx : M.mem z X) (kx : M.mem K X) (yx : M.mem y X) (rx : M.mem R X) :
    ColumnIn M X T c z K y R ↔ Column M T c z K y R := by
  have core w (wx : M.mem w X) :
      (∃ k, M.mem k X ∧ ∃ d, M.mem d X ∧ ∃ m, M.mem m X ∧ ∃ p, M.mem p X ∧
        OrderedIn M X k K w ∧ OrderedIn M X d z k ∧ IsPair M X d d m ∧
          OrderedIn M X p c m ∧ M.mem p y) ↔ M.mem (Plug M c z K w) y := by
    constructor
    · rintro ⟨k,ki,d,di,m,mi,p,pi,h,i,l,r,b⟩
      rw [(ordered_in_iff tr pi cx mi).mp r,(isPair_iff tr di di mi).mp l,
        (ordered_in_iff tr di zx ki).mp i,(ordered_in_iff tr ki kx wx).mp h] at b
      exact b
    intro py
    have px := tr _ yx _ py
    have mx := (ordered_parts tr px).2
    have dx := tr _ mx (M.ordered z (M.ordered K w)) ((M.laws.pair_spec _ _ _).mpr (.inl rfl))
    have ki := (ordered_parts tr dx).2
    exact ⟨_,ki,_,dx,_,mx,_,px,(ordered_in_iff tr ki kx wx).mpr rfl,
      (ordered_in_iff tr dx zx ki).mpr rfl,(isPair_iff tr dx dx mx).mpr rfl,
      (ordered_in_iff tr px cx mx).mpr rfl,py⟩
  constructor
  · intro h w
    have he wx := (h w wx).trans (and_congr Iff.rfl (core w wx))
    exact ⟨fun wr => (he (tr _ rx _ wr)).mp wr,fun u => (he (tr _ tx _ u.1)).mpr u⟩
  exact fun h w wx => (h w).trans (and_congr Iff.rfl (core w wx).symm)

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
