import IU13BMountPolicyCodeEmpty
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

def ScheduleEntry (M : ZFCModel.{0}) (Ω zero δ Raw Free Window q pair : M.obj) :=
  ∃ p c, pair = M.ordered p c ∧ Plain M Raw Free zero q p ∧ Plain M Raw Free zero q c ∧
    ∀ U Sat, M.atPair Window U Sat → ∀ g, M.Map g Ω U → ∀ x b, M.atPair g zero x → M.atPair g q b →
      (M.atPair Sat p g ↔ Tall M U δ x b) ∧
      (M.atPair Sat c g ↔ M.Ordinal b ∧ ∃ s t, s = M.succ b ∧ t = M.succ s ∧ MaxOrdinal M U t)

theorem schedule_graph (M : ZFCModel.{0}) (δ Raw Free Window P : M.obj) :
    ∃ R, M.Rel M.omega P R (ScheduleEntry M M.omega M.empty δ Raw Free Window) := by
  exact M.relate M.omega P (push M.omega (push M.empty (push δ (push Raw (push Free (M.env Window))))))
    (fun s => ScheduleEntry M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) (s 1))
    (by unfold ScheduleEntry Plain Tall BoundBy MaxOrdinal; sets16410)

def Schedule (M : ZFCModel.{0}) (δ Raw Free Window Codes bank : M.obj) :=
  ∀ q, M.mem q M.omega → ∃ p c, M.atPair bank q (M.ordered p c) ∧
    (∀ y, M.atPair bank q y → y = M.ordered p c) ∧
    M.mem p Codes ∧ M.mem c Codes ∧ Plain M Raw Free M.empty q p ∧ Plain M Raw Free M.empty q c ∧
    ∀ U Sat, M.atPair Window U Sat → ∀ g, M.Map g M.omega U →
      (M.atPair Sat p g ↔ Tall M U δ (M.app g M.empty) (M.app g q)) ∧
      (M.atPair Sat c g ↔ Latest M U (M.app g q))

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
