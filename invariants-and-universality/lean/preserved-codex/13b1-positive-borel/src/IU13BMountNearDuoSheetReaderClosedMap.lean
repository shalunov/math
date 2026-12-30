import IU13BMountNearDuoSheetReaderImageEnvelops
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
def ClosedMap (e₁ : Equipped a₁ Tree Subtype High Cap)
    (P k τ w u i z b : M.obj) :=
  ∃ F ρ L Y j l t R, levels M z F ∧ M.mem z ρ ∧ M.mem ρ δ ∧
    M.mem L P ∧ M.mem Y P ∧ M.mem j P ∧ M.mem R (M.app F z) ∧
    M.mem u L ∧ M.mem u (M.app j R) ∧ Derived.Bridge M z F Y j τ ρ L l t ∧
    Column M (M.app F τ) b (M.app a₁.enc M.empty) (key a₁ k) (M.app e₁.payload w) R ∧
    Encloses M P M.omega ρ L ∧ HasLists M L L ∧
    ∀ H C, Records M z F τ H C → Overlap M P δ H C j L ρ i ∧ RegistersInside M P ρ j C

theorem closed_map (cf : M.Cofinality θ θ) (dt : M.mem δ θ) (ad : M.mem α δ)
    (env : Envelope a₁ α ρ d T j f U μ V P' f')
    (m : AtCut e₁ d v R (M.app V μ) P' f') (stock : Supplies p₀ I₀ E₀ (M.app V μ))
    (zd : M.mem z δ) (zr : M.mem z ρ) (cut : Inaccessible M z) (tz : M.mem τ z)
    (law : ImageEnvelops e₁ P' f' q k c b)
    (ent : Entered e₁ f' τ q w) (sent : Entered e₁ f' i (M.succ k) u)
    (paid : M.mem (sample a₁ q c τ) (M.app e₁.payload w))
    (scene : Scene M P' M.empty M.omega (M.app f' δ) (M.app f' Tower) (M.app f' a₁.sats)
      (M.app f' e₁.lang) (M.app f' e₁.payload) w u (M.succ q) (M.succ (M.succ k)) k s t) :
    ClosedMap e₁ P' k τ w u i z b := by
  obtain ⟨F,lev⟩ := a₁.stages.restrict a₁.inc.1.1 zd
  obtain ⟨ina,au,ra,bu,rb⟩ := true_ranks env zr cut lev tz
  obtain ⟨_,reg⟩ := env.original.region cf dt ad
  have eq := (delta env reg ad).1
  have dm := image_map m.arrow m.source m.target m.types stock.dx m.dom e₁.dm
  have pay := (cell m.target (m.arrow.1.2 _ m.pay).1 ent.2.2.2).2
  obtain ⟨sp,tp⟩ := scene_words m.target scene
  have zd' : M.mem z (M.app f' δ) := by rwa [eq]
  obtain ⟨a,ax,L,lu,Y,yu,j₁,ju,l,_,r,_,B,bx,J,_,za,ul,diag,jr,uj,col,encl,same⟩ :=
    law _ ent.1 _ (pair_domain dm ent.2.1).2 _ sent.1 _ (pair_domain dm sent.2.1).2
      ent.2.1 ent.2.2.1 sent.2.1 sent.2.2.1 _ pay _ sp _ tp ent.2.2.2 paid scene z zd'
      tz ina _ au _ bu ra rb
  rw [eq] at ax
  have br := decode (Cut.target_stock env dt) cut lev tz au yu lu diag
  rw [←map_at br.elem.1 jr] at uj
  refine ⟨F,a,L,Y,j₁,l,r,B,lev,za,ax,lu,yu,ju,bx,ul,uj,br,col,encl,?_,?_⟩
  · intro g mg
    exact encl.2.2 g (all_lists_below (Cut.target_stock env dt).lists (m.target _ lu) g mg) mg
  intro H C rec₀
  have ok := rec₀.2.2
  have data := same _ ok.2.1.2.1 _ ok.2.1.2.2 ok
  rwa [eq] at data
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
