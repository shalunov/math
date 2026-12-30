import B2LiveResponse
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

structure playBase (G : SharpEMDecoder V) (δ X τ W A : V.obj) : Prop where
  rank : V.Ordinal τ
  stages : levels V τ W
  large : V.mem δ τ
  parameter : V.mem X (V.app W τ)
  stock : ∀ x, V.mem x A ↔ V.Map x V.omega (V.app W τ)

theorem playBase.expose (h : playBase G δ X τ W A)
    (l : Inaccessible V δ) (v : levels V δ L)
    (r : playRow V G.C A (V.app W τ) β b U D T) :
    ∃ Y, typeDiagram G δ L X U D Y ∧ ∀ κ N, V.mem κ δ →
      namedClipping G L δ X (V.app W τ) T κ N → replyReads G L δ X κ β U D N := by
  obtain ⟨Y,y⟩ := typeKey.cut V L G.C U D δ X
  have sub : V.sub (V.app L δ) (V.app W τ) := by
    rw [← h.stages.agree v h.rank (below_top h.large) (at_top _ _)]
    exact h.stages.mono h.rank (at_top _ _) h.large
  have d := h.stages.ordinals h.rank (at_top _ _) _ h.large
  refine ⟨Y,⟨l,v,r.contains _ d,r.contains _ h.parameter,
    fun _ x => r.contains _ (sub _ x),r.truth,y⟩,?_⟩
  intro κ N k n c z cc m
  have q : V.Map z V.omega (V.app W τ) :=
    ⟨m.1,fun _ a => ⟨sub _ (v.mono l.1.1 (at_top _ _) k _ (m.2 _ a).1),(m.2 _ a).2⟩⟩
  obtain ⟨f,w,u⟩ := sharp_assignment_push_exists (sub _ (v.ordinals l.1.1 (at_top _ _) _ k)) q
  obtain ⟨g,v',i⟩ := sharp_assignment_push_exists d w
  obtain ⟨a,s,t⟩ := sharp_assignment_push_exists h.parameter v'
  obtain ⟨f',m',l',v''⟩ := r.expose cc ((h.stock _).mpr s) s
  have lift {x} (p : V.Map x V.omega (V.app W τ)) : V.Map x V.omega U :=
    ⟨p.1,fun _ y₀ => ⟨r.contains _ (p.2 _ y₀).1,(p.2 _ y₀).2⟩⟩
  exact ⟨f,g,a,f',lift w,lift v',lift s,u,i,t,m',l',(n c z).trans
    ((Iff.intro (fun x => x.2.2) (fun x => ⟨cc,m,x⟩)).trans
      ((typeTrial.read q w v' s u i t).trans v''))⟩


end IU13B2.Dyadic.InternalTree.Loom
