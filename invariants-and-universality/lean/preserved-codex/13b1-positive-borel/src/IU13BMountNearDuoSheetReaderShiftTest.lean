import IU13BMountNearDuoSheetReaderGraphBounds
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
variable {Λ Ψ Δ Ξ Φ Φ' Ω' Υ P₀ Q X₀ Y₀ A₀ B₀ Q₀ W₁ R₀ U₀ V₀ Y' : M.obj}

variable (cf : M.Cofinality μ μ) (wm : M.mem M.omega μ) (lev : levels M μ V)
variable (el : Elementary M (M.app V μ) Y j) (ty : M.isTrans Y)
variable (qx : M.mem Q (M.app V μ)) (nw : M.mem n M.omega) (src : codes M n Q U)

include cf wm lev el ty qx nw src in
theorem PairedTest.to_shift (dst : Cut.LocalStock M Y)
    (a : PairedTest M n Q (M.app j Q) U (M.app j U) D E) :
    M.mem D (M.app V μ) ∧ E = M.app j D := by
  have tx := lev.trans cf.1.1 (at_top _ _)
  have wx := lev.ordinals cf.1.1 (at_top _ _) _ wm
  have fix := (RankSets.actual_selected_omega_fixed el tx ty wx).2
  obtain ⟨ux,moved⟩ := shifted_space cf wm lev el ty qx nw src dst
  have pu := limit_power cf wm lev ux
  have low z (h : M.sub z U) := tx _ pu _ ((M.laws.power_spec _ _).mpr h)
  have small := ty _ (el.1.2 _ ux).1
  have self : M.sub (M.app j U) (M.app j U) := fun _ t => t
  have nat := tx _ wx
  have sub := M.omega_ord.1 _ nw
  obtain ⟨G,r⟩ := original_image_relation_family (U := M.app j U) el tx pu
  have good : Closed M n Q (M.app j Q) U (M.app j U) G := by
    constructor
    · intro i l b c d e atomPair
      have accept (v : Prop) (p : atom M U d i l v) (q : atom M (M.app j U) e i l v) :
          M.atPair G d e := by
        have du : M.sub d U := fun _ hd => ((p _).mp hd).1
        exact (r _ _).mpr ⟨du,image_slice_atom el tx ty qx ux (low _ du)
          (nat _ (sub _ b)) (nat _ (sub _ c)) (fix _ (sub _ b)) (fix _ (sub _ c))
          b c src moved self (ty _ (el.1.2 _ qx).1) v p q⟩
      exact atomPair.elim (fun z => accept True z.1 z.2) (fun z => accept False z.1 z.2)
    · intro d e p l t b c
      obtain ⟨du,de⟩ := (r _ _).mp p
      have lu : M.sub l U := fun _ hl => ((b _).mp hl).1
      exact (r _ _).mpr ⟨lu,image_slice_minus el small self ux (low _ du) (low _ lu) de b c⟩
    · intro d e l t p q x y b c
      obtain ⟨du,de⟩ := (r _ _).mp p
      obtain ⟨lu,lt⟩ := (r _ _).mp q
      have xu : M.sub x U := fun _ hx => du _ ((b _).mp hx).1
      exact (r _ _).mpr ⟨xu,image_slice_meet el small (low _ du) (low _ lu) (low _ xu) de lt b c⟩
    intro i hi d e p l t b c
    obtain ⟨du,de⟩ := (r _ _).mp p
    have lu : M.sub l U := by
      intro z hz
      obtain ⟨_,_,m,_⟩ := (b _).mp hz
      exact (src _).mpr m
    obtain ⟨R,rel⟩ := actual_replace_relation M U Q n d i
    have rx := limit_graph cf wm lev ux qx rel.1
    have sides x y (h : M.atPair R x y) : M.mem x U ∧ M.mem y Q := by
      obtain ⟨u,v,k,t,eq⟩ := rel.1 _ h
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
      exact ⟨k,t⟩
    refine (r _ _).mpr ⟨lu,image_slice_project el tx ty qx ux (low _ du) (low _ lu) rx
      (nat _ nw) (nat _ (sub _ hi)) (fix _ (sub _ hi)) (fix _ nw) hi src moved self
      (fun _ z => z) du rel ?_ de b c⟩
    intro s y _ _ h
    exact ⟨_,(image_sides el tx ty ux qx rx sides h).2,h⟩
  obtain ⟨du,img⟩ := (r _ _).mp (a _ good)
  have e := (el.sub_iff tx ty (low _ du) ux).mpr du
  exact ⟨low _ du,M.laws.ext _ _ (fun x =>
    (img x).trans ⟨And.right,fun hx => ⟨e x hx,hx⟩⟩)⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

