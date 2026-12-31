import Directed.FiberSpill
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

namespace Game
variable {a₀ b₀ : Γ → Fn M} {r : Γ → N M}
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid RR.Internal.Cubical
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ b₁ c₁ d₁ u v w₁ : N M} {f₁ g₁ : Fn M} {U₀ : N M → Prop}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4900

def recipe (f : Fn M) (L : N M → Real M → Prop) (j : N M) :=
  minim (fun z => ratioOK (size (L j) (f j)) j (lo z) (hi z))

def approxDraw (f : Fn M) (L : N M → Real M → Prop) (j : N M) :=
  allocation (f j) (lo (recipe f L j)) (portions (L j) (f j) (hi (recipe f L j)))

theorem ratioD {s : Γ → N M} (a : Num A p) (i : Num A q) (m : Num A r) (w : Num A s) :
    D A (fun z => ratioOK (p z) (q z) (r z) (s z)) :=
  let x := stretchD (Num.const 1) i.s
  let y := stretchD (Num.const 1) m
  let b := timesD w a
  (b.le y).and ((timesD x y).le ((timesD x b).add y))

theorem recipeD (h : Inside f) (a : ChoiceDef M L) (j : Num A p) :
    Num A (fun z => recipe f L (p z)) := by
  let n := (FnV.fixed h).call j
  have s := Predictor.measureD (P:=fun z => L (p z)) n (a j.up.up (RV.view (V.last _)))
  let t := Num.norm (V.last A)
  exact minD (P:=fun z v => ratioOK (size (L (p z)) (f (p z))) (p z) (lo v) (hi v))
    (ratioD s.up j.up t.lo t.hi)

theorem good_recipe (q : 0 < size E k) (i : N M) :
    let z := minim (fun z => ratioOK (size E k) i (lo z) (hi z))
    ratioOK (size E k) i (lo z) (hi z) :=
  (min_spec (P:=fun z => ratioOK (size E k) i (lo z) (hi z))
    (fun z => ratioD (Num.const _) (Num.const _) z.lo z.hi) (find_ratio q i)).1

theorem approxDrawD (h : Inside f) (a : ChoiceDef M L) :
    FamilyD M (approxDraw f L) := by
  intro Γ A j _ i x
  let n := (FnV.fixed h).call i
  let t := recipeD h a i
  have b : FnV A (fun z => portions (L (j z)) (f (j z)) (hi (recipe f L (j z)))) :=
    timesD t.hi.up (Num.cond (a i.up (atomD n.up (Num.norm (V.last _)))) (Num.const _) (Num.const _))
  exact allocationD n t.lo b x

def shadows (f : Fn M) (L : N M → Real M → Prop) (W : Real M) :=
  ∀ k l b, ∃ j, b ≤ j ∧ Thin
    (fun x => ¬Agree (decodeLaw W x) (approxDraw f L j x) k) l

theorem shadows_exist (ad : AD M) (h : Inside f) (a : ChoiceDef M L) (u : ∀ j, j ≤ f j) :
    ∃ W, shadows f L W := by
  have e (j) : Region M (L j) := fun x => a (Num.const _) x
  obtain ⟨σ,v,w⟩ := ordered_compact (approxDrawD h a)
    (fun j => ordered_down (allocation_ordered (scaled_in (slots_in (e j) _) _) _ _) (u j))
  obtain ⟨C,τ,_,y,r⟩ := version ad v
  refine ⟨C,fun k l b => ?_⟩
  obtain ⟨j,s,z⟩ := w k (S l) b
  refine ⟨j,s,(z.either (r _)).sub ?_⟩
  intro x m
  apply or_iff_not_imp_right.mpr
  intro d
  have q : σ x = decodeLaw C x :=
    (not_not.mp d).trans (reads_unique (y x) (reads_total C x).choose_spec)
  rwa [q]

end Game

end Observation

end Directed
