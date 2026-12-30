import IU13BMountPolicyStrictTree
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

abbrev triple (M : ZFCModel.{0}) (i : M.obj) := M.succ (M.succ (M.succ i))

def Lists (M : ZFCModel.{0}) (z q f : M.obj) :=
  ∃ i x a b c, M.mem i q ∧ a = M.succ i ∧ b = M.succ a ∧ c = M.succ b ∧
    M.atPair f z x ∧ M.atPair f c x

def Installed (M : ZFCModel.{0}) (Ω z Raw Idx e n : M.obj) :=
  M.mem n Ω ∧ M.mem (Rule5.Frame.raw M e Idx z) Raw ∧ ∀ t i j, Rule5.Frame.edge M e t i j → M.mem i n

def CodeLists (M : ZFCModel.{0}) (Ω z Raw Idx Window Free Nm q bound : M.obj) :=
  ∀ e n, Installed M Ω z Raw Idx e n → ∃ a m i, Installed M Ω z Raw Idx a m ∧
    M.sub n m ∧ Extends M e n a ∧ M.mem i m ∧
    ∀ E l, Installed M Ω z Raw Idx E l → Extends M a m E → ∀ U S, M.atPair Window U S →
      (∀ f, M.Map f Ω U → (M.atPair S (Rule5.Frame.packet M E Idx i Nm) f ↔ Lists M z q f)) ∧
      ∀ j, M.mem j Ω → M.atPair Free (Rule5.Frame.raw M E Idx i) j → M.mem j bound

theorem address_in (a b c d : Nat) :
    M.D (fun s => M.mem (Rule5.Frame.raw M (s a) (s b) (s c)) (s d)) := by
  have t : M.D (fun s => ∃ x, x = M.ordered (s a) (s b) ∧ M.atPair (s d) x (s c)) := by sets16410
  exact t.congr fun _ => ⟨by rintro ⟨_,rfl,h⟩; exact h,fun h => ⟨_,rfl,h⟩⟩

theorem address_free (a b c d j : Nat) :
    M.D (fun s => M.atPair (s d) (Rule5.Frame.raw M (s a) (s b) (s c)) (s j)) := by
  have t : M.D (fun s => ∃ x y, x = M.ordered (s a) (s b) ∧ y = M.ordered x (s c) ∧
    M.atPair (s d) y (s j)) := by sets16410
  exact t.congr fun _ => ⟨by rintro ⟨_,_,rfl,rfl,h⟩; exact h,fun h => ⟨_,_,rfl,rfl,h⟩⟩

theorem address_truth (a b c d j m : Nat) :
    M.D (fun s => M.atPair (s d) (Rule5.Frame.packet M (s a) (s b) (s c) (s m)) (s j)) := by
  have t : M.D (fun s => ∃ x y z, x = M.ordered (s a) (s b) ∧ y = M.ordered x (s c) ∧
    z = M.ordered y (s m) ∧ M.atPair (s d) z (s j)) := by sets16410
  exact t.congr fun _ => ⟨by rintro ⟨_,_,_,rfl,rfl,rfl,h⟩; exact h,fun h => ⟨_,_,_,rfl,rfl,rfl,h⟩⟩

theorem definable_lists :
    M.D (fun s => ∃ a b c, a = M.succ (s 0) ∧ b = M.succ a ∧ c = M.succ b ∧
      CodeLists M (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) c) := by
  unfold CodeLists Installed Extends Rule5.Frame.edge Lists
  repeat first | apply address_in | apply address_truth | apply address_free | apply D.succEq | apply D.atom | apply D.atPair | apply D.graph | apply D.sub | apply D.both | apply D.iff | apply D.imp | apply D.some | apply D.every

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
