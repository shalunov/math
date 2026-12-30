import IU13BMountPolicyCodeFiniteReached
import IU13BMountPolicyCodeFirstColumn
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

include o tower src in
theorem unary_reached (dt : M.mem δ θ) (ar : M.mem A (M.app W δ)) (ba : M.mem z A)
    (read : ∀ s, M.mem s I₁ → ∀ u, M.mem u (M.app S₁ s) →
      M.app k (M.app (M.app B₁ s) (M.app (M.app Q₁ s) u)) = M.app (M.app j u) s)
    (xA : M.mem x (M.app f A)) : ∃ y, M.mem y T₁ ∧ M.app k y = M.app c x := by
  obtain ⟨_,_,_,_,kit⟩ := tower.source.finite.kit
  have inc := tower.within dt
  have win := src.plane.window (inc _ ar) tower.regular.2.1 (src.constants.values _ (inc _ ar))
  obtain ⟨p,⟨b,v,D,C,bx,va,partialMap,hit,vc,rfl⟩,rfl⟩ := (win _).mp xA
  have dv := ((kit.unary.edge hit kit.core.trans).2 _ va).mp vc
  have kr := tower.tables.crit
  obtain ⟨l,lm,_,_,readl⟩ := actual_selected_partial_family a₀.inc a₀.stages
    tower.source.arrow kit.core.trans kit.trans inc kr ar kr ba partialMap
  have vk := kit.below _ va
  have c₀ := o.seeds.coordinates
  obtain ⟨si,zn⟩ := single_label o va
  have dr := (c₀.domains.2 _ si).1
  obtain ⟨u,um,law⟩ := first_column (c₀.stock _ si) zn lm
  have lx := inc _ (Rule5.rank_map_mem a₀.inc a₀.stages kr ar lm)
  have ux := inc _ (Rule5.rank_map_mem a₀.inc a₀.stages dr ar um)
  have moved := elementary_literal_map_image tower.source.arrow kit.core.trans kit.trans
    (inc _ kr) (inc _ ar) lx lm
  have un := (o.sections _ si).1
  have z₁ := kit.core.trans _ (inc _ (Rule5.rank_omega_mem a₀.inc a₀.stages)) _ M.laws.infinity.1.1
  have ze := (actual_selected_omega_fixed kit.elem kit.core.trans kit.trans
    (inc _ (Rule5.rank_omega_mem a₀.inc a₀.stages))).2 _ M.laws.infinity.1.1
  have se : M.atPair (Rule5.unarySeed M v) (M.app j M.empty) v := by
    rw [ze]; exact Rule5.unary_entry M v
  have image := push_first tower.source.arrow kit.core.trans kit.trans (inc _ dr) z₁ lx ux
    law un se (moved.2 _ vk).2
  have lifted := elementary_literal_map_image tower.source.arrow kit.core.trans kit.trans
    (inc _ dr) (inc _ ar) ux um
  have row := (o.diagrams.rows _ si).2
  have us := (row.stock _).mpr um
  have tgt := ((o.mount.stage _ si).1.map.2 _ (row.map.2 _ us).1).1
  have act : IU13B1.Neeman.Entry M (M.app R θ) d α E b v :=
    ⟨bx,va,D,C,⟨partialMap.1,LevyGraph.of_map ⟨partialMap.2.map.1,fun _ id =>
      ⟨kit.core.trans _ (inc _ ar) _ (partialMap.2.map.2 _ id).1,(partialMap.2.map.2 _ id).2⟩⟩⟩,hit,vc⟩
  exact ⟨_,tgt,(read _ si _ us).trans ((map_at lifted image).trans
    ((readl _ dv vk).trans (src.factor.read _ _ act).symm))⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
