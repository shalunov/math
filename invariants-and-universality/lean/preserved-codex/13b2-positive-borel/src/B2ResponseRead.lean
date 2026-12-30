import B2ArenaShrink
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

variable {G : SharpEMDecoder V} {A₀ B₀ : V.obj}

def replyReads (G : SharpEMDecoder V) (L δ X κ β U D N : V.obj) :=
  ∀ c z, V.mem c G.C → V.Map z V.omega (V.app L κ) →
    ∃ f h y l, V.Map f V.omega U ∧ V.Map h V.omega U ∧ V.Map y V.omega U ∧
      sharpAssignmentPush V z f κ ∧ sharpAssignmentPush V f h δ ∧
      sharpAssignmentPush V h y X ∧ V.Map l V.omega U ∧ sharpAssignmentPush V y l β ∧
      (V.atPair N c z ↔ V.atPair D c l)

theorem arenaRanks.read (p : arenaRanks G δ X γ H A j i τ W A₀ B₀ b)
    (a : Inaccessible V δ) (v : levels V δ L)
    (r : playRow V G.C A₀ (V.app W τ) β (plusThree V β) U D R)
    (e : ∀ c z, V.mem c G.C → V.mem z A₀ → (V.atPair R c z ↔ V.atPair T c z))
    (k : V.mem κ δ) (n : namedClipping G L δ X (V.app H γ) T κ N) :
    replyReads G L δ X κ β U D N := by
  intro c z cc m
  have sub : V.sub (V.app L δ) (V.app W τ) := by
    rw [← p.lower.agree v p.rank (below_top p.woodin) (at_top _ _)]
    exact p.lower.mono p.rank (at_top _ _) p.woodin
  have q : V.Map z V.omega (V.app W τ) :=
    ⟨m.1,fun _ h => ⟨sub _ (v.mono a.1.1 (at_top _ _) k _ (m.2 _ h).1),(m.2 _ h).2⟩⟩
  obtain ⟨f,l,u⟩ := sharp_assignment_push_exists (sub _ (v.ordinals a.1.1 (at_top _ _) _ k)) q
  obtain ⟨g,h,w'⟩ := sharp_assignment_push_exists (p.lower.ordinals p.rank (at_top _ _) _ p.woodin) l
  obtain ⟨y,s,t⟩ := sharp_assignment_push_exists p.parameter h
  have lift {B x : V.obj} (le : V.sub (V.app W τ) B)
      (u : V.Map x V.omega (V.app W τ)) : V.Map x V.omega B :=
    ⟨u.1,fun _ b => ⟨le _ (u.2 _ b).1,(u.2 _ b).2⟩⟩
  have yc := (p.inputs y).mpr s
  obtain ⟨f',m',l',v'⟩ := r.expose cc yc s
  have rep : V.atPair N c z ↔ V.atPair T c y :=
    (n c z).trans ((Iff.intro (fun x => x.2.2) (fun x => ⟨cc,m,x⟩)).trans
      (typeTrial.read (lift p.contain.1 q) (lift p.contain.1 l)
        (lift p.contain.1 h) (lift p.contain.1 s) u w' t))
  exact ⟨f,g,y,f',lift r.contains l,lift r.contains h,lift r.contains s,u,w',t,m',l',
    rep.trans ((e _ _ cc yc).symm.trans v')⟩


end IU13B2.Dyadic.InternalTree.Loom
