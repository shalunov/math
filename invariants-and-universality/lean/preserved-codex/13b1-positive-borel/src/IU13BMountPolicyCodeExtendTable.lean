import IU13BMountPolicyCodeRenew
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

theorem extend_table (sub : M.sub A B) (fm : M.Map f A X) (gm : M.Map g B Y) :
    ∃ h Z, M.Map h B Z ∧ (∀ i, M.mem i A → M.app h i = M.app f i) ∧
      ∀ i, M.mem i B → ¬ M.mem i A → M.app h i = M.app g i := by
  obtain ⟨Z,z⟩ := joined M X Y
  obtain ⟨h,r⟩ := M.relate B Z (push A (push f (M.env g)))
    (fun v => (M.mem (v 0) (v 2) ∧ M.atPair (v 3) (v 0) (v 1)) ∨
      (¬ M.mem (v 0) (v 2) ∧ M.atPair (v 4) (v 0) (v 1))) (by sets16410)
  change M.Rel B Z h (fun i y => (M.mem i A ∧ M.atPair f i y) ∨
    (¬ M.mem i A ∧ M.atPair g i y)) at r
  obtain ⟨hm,read⟩ := r.map (by
    intro i ib
    by_cases ia : M.mem i A
    · refine ⟨_,(z _).mpr (.inl (fm.2 _ ia).1),.inl ⟨ia,(fm.2 _ ia).2⟩,?_⟩
      rintro y _ (⟨_,p⟩|⟨n,_⟩)
      · exact (map_at fm p).symm
      exact (n ia).elim
    refine ⟨_,(z _).mpr (.inr (gm.2 _ ib).1),.inr ⟨ia,(gm.2 _ ib).2⟩,?_⟩
    rintro y _ (⟨n,_⟩|⟨_,p⟩)
    · exact (ia n).elim
    exact (map_at gm p).symm)
  refine ⟨h,Z,hm,?_,?_⟩
  · intro i ia
    exact (map_at fm ((read i (sub _ ia)).resolve_right (fun h => h.1 ia)).2).symm
  intro i ib ni
  exact (map_at gm ((read i ib).resolve_left (fun h => ni h.1)).2).symm

theorem taller (o : M.Ordinal α) (b : M.mem θ α) : M.sub (M.succ θ) (M.succ α) := by
  intro i hi
  exact below_top (((M.mem_succ _ _).mp hi).elim (o.1 _ b i) (fun eq => eq.symm ▸ b))

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
