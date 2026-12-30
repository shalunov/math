import IU13BMountPolicyMinimum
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

variable {𝓔 : ZFCModel.{0}} {ι : Inclusion M 𝓔}
variable (q : Ground M δ W Clock)

variable {enumE indexE leadE histE playE moveE labE : 𝓔.obj}
variable (ex : Expansion ι q enumE moveE indexE leadE) (t₀ : Track ι q moveE histE playE)
include ex t₀

open IU13B1.RankClock
variable {Rank Sats Lang Codes θ α β ν : M.obj}

variable {Sat mark : M.obj}
variable (inc : Inaccessible M δ) (lev : levels M δ W) (av : Available ι δ W enumE)
    (lm : M.Map Lang q.atoms.types (M.power Codes)) (pm : M.Map q.payload q.atoms.types (M.power Codes))
    (auth : ∀ u s t, q.atoms.node u s t ↔ ActualPayloadNode M q.payload q.marks u s t)
include inc lev av lm pm auth

theorem Ground.lower (pr : Previous ι q histE moveE j k t u w)
    (sm : M.Map s (M.succ k) M.two) (sp : 𝓔.sub (ι.j s) playE)
    (tm : M.Map t' (M.succ k) M.omega) (pred : GStarPred M (M.succ k) k t' t)
    (vm : M.Map V (M.succ k) Γ) (vl : 𝓔.sub (ι.j V) labE)
    (rank : M.atPair Rank (M.succ β) U) (sat : M.atPair Sats (M.succ β) Sat)
    (gm : M.Map g M.omega U) (tu : NativeRule6Tuple M S V (M.succ k) β g)
    (marked : M.atPair q.marks (M.ordered s t') mark) (hit : M.atPair Sat mark g)
    (cof : ∀ b, M.mem b δ → ∃ d x, M.mem d δ ∧ M.mem b d ∧
      Issued q Lang Sat g (M.succ (M.succ (M.succ k))) w mark d x) :
    Appears ι q Rank Sats Lang S Γ β histE labE := by
  obtain ⟨_,_,_,_,_,pr',_,_,_,issued,_⟩ :=
    q.occurs ex t₀ inc lev av lm pm auth pr sm sp tm pred marked hit cof
  obtain ⟨ut,_,_,_,_,_,truth⟩ := issued
  exact q.enter ex t₀ pr' vm vl ⟨_,_,_,_,_,_,rfl,rank,sat,(lm.2 _ ut).2,(pm.2 _ ut).2,
    gm,slots_iff.mpr tu,truth⟩

end Policies
end Arena
end IU13B1.Neeman
