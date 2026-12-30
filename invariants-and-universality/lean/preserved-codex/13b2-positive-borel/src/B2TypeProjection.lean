import B2UnboundedTypes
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

/-- Projection onto the actual language at τ, including the additional
    constant naming τ. The input assignment is a map on internal ω. -/
def readsType (G : SharpEMDecoder V) (δ W X U D τ T : V.obj) :=
  ∀ c z, V.mem c G.C → V.Map z V.omega (V.app W τ) →
    ∃ r s a, V.Map r V.omega U ∧ V.Map s V.omega U ∧ V.Map a V.omega U ∧
      sharpAssignmentPush V z r τ ∧ sharpAssignmentPush V r s δ ∧ sharpAssignmentPush V s a X ∧
      (V.atPair T τ (V.ordered c z) ↔ V.atPair D c a)

variable {G : SharpEMDecoder V}

theorem typeDiagram.reads (t : typeDiagram G δ W X U D H) (τd : V.mem τ δ)
    (e : ∀ c z, V.mem c G.C → V.Map z V.omega (V.app W τ) →
      (V.atPair T τ (V.ordered c z) ↔ V.atPair H τ (V.ordered c z))) :
    readsType G δ W X U D τ T := by
  intro c z l m
  have v := t.stages
  have o := t.large.1.1
  have u : V.Map z V.omega U :=
    ⟨m.1,fun _ a => ⟨t.contains _ (v.mono o (at_top _ _) τd _ (m.2 _ a).1),(m.2 _ a).2⟩⟩
  obtain ⟨r,a,y⟩ := sharp_assignment_push_exists (t.contains _ (v.ordinals o (at_top _ _) _ τd)) u
  obtain ⟨s,b,w⟩ := sharp_assignment_push_exists t.delta a
  obtain ⟨f,p,q⟩ := sharp_assignment_push_exists t.parameter b
  exact ⟨r,s,f,a,b,p,y,w,q,(e c z l m).trans ((t.test τd l m).trans
    (typeTrial.read u a b p y w q))⟩

theorem typeStage.project (s : typeStage V δ W H ρ κ A T) (p : jointMark V δ W H ρ Z)
    (t : typeDiagram G δ W X U D H) (m : V.Map ρ δ (V.app W δ))
    (e : localMove V δ W Z κ ℓ θ R Y j A)
    (v : typeWindow G δ W τ b) (q : columnCover V W ρ b ℓ) :
    ∀ β, V.mem β τ ∨ β = τ → readsType G δ W X U D β (V.app e.f T) := by
  intro β y
  have n := t.large.1.1
  have h := y.elim ((ord_mem n v.2.1).1 _ v.1 _) (fun r => r.symm ▸ v.1)
  refine t.reads (n.1 _ v.2.1 _ h) ?_
  intro c z l a
  exact s.local_read p t.bound m e q ((ord_mem n e.issuer.ellδ).1 _ q.high _ h)
    (v.2.2 β c z y l a)

end IU13B2.Dyadic.InternalTree.Loom
