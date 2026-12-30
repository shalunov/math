import IU13BMountPolicyCodeGrow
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

variable {p₀ : Policy e Clock νH} {r₀ : GStarRound M}

variable {hist : M.obj}

theorem same_entries (hm : M.Map h A X) (gm : M.Map g B Y)
    (ia : M.mem i A) (ib : M.mem i B) (eq : M.app h i = M.app g i) (v : M.obj) :
    M.atPair h i v ↔ M.atPair g i v := by
  constructor
  · intro hv
    rw [←map_at hm hv,eq]
    exact (gm.2 _ ib).2
  intro gv
  rw [←map_at gm gv,←eq]
  exact (hm.2 _ ia).2

theorem regular_twins (inc : Inaccessible M δ) (lev : levels M δ W) (Worlds Γ : M.obj) :
    ∃ θ Tower νL νH, ∃ a₀ : Materials M δ W θ Tower νL (M.app W δ) M.empty,
      M.Cofinality θ θ ∧ M.mem δ θ ∧ M.mem Worlds (M.app Tower νL) ∧
      M.mem (M.succ (triple M νL)) νH ∧ M.mem (M.succ νH) (M.succ θ) ∧
      AgreesAt M Worlds Γ a₀.codes Tower a₀.sats νL νH := by
  obtain ⟨t,L,l,r,old,member,gap,rt,agree⟩ := twins inc lev Worlds Γ
  obtain ⟨θ,reg,tθ⟩ := Derived.regular_room old.ord
  obtain ⟨U,uh⟩ := levels.exists_of_ordinal reg.1.1
  obtain ⟨a,eq,_,_,_,_,_,_,_,_,_,prev⟩ := old.grow reg.1.1 tθ uh
  have sub := taller reg.1.1 tθ
  obtain ⟨_,um⟩ := uh.1
  obtain ⟨_,lm⟩ := old.lev.1
  have rows i (it : M.mem i (M.succ t)) := uh.agree old.lev reg.1.1 (below_top tθ) it
  have pt := below_le old.ord old.anchor (at_top _ _)
  have bound := reg.1.1.1 _ tθ _ (old.ord.1 _ pt _ old.high)
  have test k v C B S i (it : M.mem (M.succ i) (M.succ t)) :
      AtHeight M M.empty M.omega U a.sats i S k v C B ↔
        AtHeight M M.empty M.omega L old.sats i S k v C B := by
    refine exists_congr fun η => exists_congr fun Y => exists_congr fun Sat =>
      exists_congr fun f => and_congr_right fun h => ?_
    subst η
    exact and_congr (same_entries um lm (sub _ it) it (rows _ it) _)
      (and_congr (same_entries a.satMap old.satMap (sub _ it) it (prev _ it) _) Iff.rfl)
  refine ⟨θ,U,l,r,a,reg,bound,by rw [rows _ (below_top pt)]; exact member,gap,sub _ rt,?_⟩
  rw [eq]
  intro S k v C B sw kw vm cs bs
  exact (test _ _ _ _ _ _ old.anchor).trans
    ((agree S k v C B sw kw vm cs bs).trans (test _ _ _ _ _ _ rt).symm)

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
