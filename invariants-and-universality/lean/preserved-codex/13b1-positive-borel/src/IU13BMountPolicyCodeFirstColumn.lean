import IU13BMountPolicyCodePushFirst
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

open RankSets
variable {Y₁ Z₁ I₁ K₁ Z₂ V₁ E₁ E₂ G₁ W₁ q₁ T₁ f₁ : M.obj}
variable {D₀ : ZFCModel.{0}}

variable {O₁ N₁ D₁ P₁ F₁ L₁ J₁ Q₁ S₁ C₁ B₁ : M.obj}
variable (o : SelectedOriginal M (M.app W δ) Signed d α θ A R Y j I₁ O₁ N₁ D₁ P₁ F₁
  L₁ J₁ Q₁ S₁ T₁ C₁ B₁ f₁)
variable (tower : TowerRead a₀ β g q d i α a Signed Lq B K R Y j E F H l r)
variable (src : ShortIssuer M (M.app R θ) Y j W d α E F H T U P G f c)

include o in
theorem single_label (va : M.mem v α) :
    M.mem (Rule5.unarySeed M v) I₁ ∧ M.mem M.empty (M.app N₁ (Rule5.unarySeed M v)) := by
  obtain ⟨S,cs⟩ := M.map_space M.one α
  have stock : Rule5.SupportStock M M.one α S := fun p => (cs _).trans supportMap_iff.symm
  have sm := (cs _).mp (Rule5.unary_in_stock stock va)
  have si := (o.seeds.coordinates.members (Rule5.unarySeed M v)).mpr
    ⟨⟨M.one,M.laws.infinity.1.2 _ M.laws.infinity.1.1,LevyGraph.of_map sm⟩,by
      intro i j x p q
      have l := (pair_domain sm p).1
      have r := (pair_domain sm q).1
      exact (((M.mem_succ _ _).mp l).resolve_left (M.laws.empty_spec _)).trans
        (((M.mem_succ _ _).mp r).resolve_left (M.laws.empty_spec _)).symm⟩
  exact ⟨si,(pair_domain (o.seeds.coordinates.labels _ si) (Rule5.unary_entry M v)).1⟩

theorem first_column (stock : codes M n d D) (zn : M.mem M.empty n)
    (gm : M.Map g d A) : ∃ u, M.Map u D A ∧
      ∀ s a b, M.mem s D → M.atPair s M.empty a → M.atPair g a b → M.atPair u s b := by
  obtain ⟨R,rel⟩ := M.relate D A (push M.empty (M.env g))
    (fun w => ∃ a, M.atPair (w 0) (w 2) a ∧ M.atPair (w 3) a (w 1)) (by sets16410)
  change M.Rel D A R (fun s b => ∃ a, M.atPair s M.empty a ∧ M.atPair g a b) at rel
  obtain ⟨u,um,read⟩ := select rel (by
    intro t td
    have p := ((stock _).mp td).2 _ zn
    exact ⟨_,(gm.2 _ p.1).1,_,p.2,(gm.2 _ p.1).2⟩)
  refine ⟨u,um,?_⟩
  intro s a b sd sa ab
  obtain ⟨a',sa',ab'⟩ := read _ sd
  have eq := (map_at ((stock _).mp sd) sa').symm.trans (map_at ((stock _).mp sd) sa)
  subst a'
  rw [←map_at gm ab, map_at gm ab']
  exact (um.2 _ sd).2

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
