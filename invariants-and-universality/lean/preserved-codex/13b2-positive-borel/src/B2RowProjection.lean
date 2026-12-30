import B2OriginalPair
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V}

theorem originalPair.diagram (p : originalPair G δ X γ H A j i)
    (a : Inaccessible V δ) (v : levels V δ W)
    (r : playRow V G.C A (V.app H γ) j b U D T) :
    ∃ Y, typeDiagram G δ W X U D Y := by
  obtain ⟨Y,l⟩ := typeKey.cut V W G.C U D δ X
  have d := p.height.ordinals p.bound (at_top _ _) _ p.large
  refine ⟨Y,a,v,r.contains _ d,r.contains _ p.tree,?_,r.truth,l⟩
  rw [← p.height.agree v p.bound (below_top p.large) (at_top _ _)]
  exact fun _ h => r.contains _ (p.height.mono p.bound (at_top _ _) p.large _ h)

theorem originalPair.inputs (p : originalPair G δ X γ H A j i)
    (a : Inaccessible V δ) (v : levels V δ W)
    (k : V.mem κ δ) (m : V.Map z V.omega (V.app W κ)) :
    ∃ f u y, V.Map z V.omega (V.app H γ) ∧ V.Map f V.omega (V.app H γ) ∧ V.Map u V.omega (V.app H γ) ∧
      V.Map y V.omega (V.app H γ) ∧ sharpAssignmentPush V z f κ ∧
      sharpAssignmentPush V f u δ ∧ sharpAssignmentPush V u y X ∧ V.mem y A := by
  have sub : V.sub (V.app W δ) (V.app H γ) := by
    rw [← p.height.agree v p.bound (below_top p.large) (at_top _ _)]
    exact p.height.mono p.bound (at_top _ _) p.large
  have d := p.height.ordinals p.bound (at_top _ _) _ p.large
  have q : V.Map z V.omega (V.app H γ) :=
    ⟨m.1,fun _ h => ⟨sub _ (v.mono a.1.1 (at_top _ _) k _ (m.2 _ h).1),(m.2 _ h).2⟩⟩
  obtain ⟨f,l,u⟩ := sharp_assignment_push_exists (sub _ (v.ordinals a.1.1 (at_top _ _) _ k)) q
  obtain ⟨g,r,w'⟩ := sharp_assignment_push_exists d l
  obtain ⟨y,s,t⟩ := sharp_assignment_push_exists p.tree r
  exact ⟨f,g,y,q,l,r,s,u,w',t,(p.parameters _).mpr s⟩


end IU13B2.Dyadic.InternalTree.Loom
