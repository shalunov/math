import B2RivalRestore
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

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {C EL ER ML MR Fl Fr Bdy o : V.obj}

/-- Pick the first limit rank containing the tree and the Woodin.
    This is a choice of rank parameter before the game is played. -/
def firstArenaRank (V : ZFCModel.{0}) (X δ τ : V.obj) :=
  (∀ x, V.mem x τ → V.mem (V.succ x) τ) ∧
  ∀ σ H, V.Ordinal σ → levels V σ H → V.mem δ σ →
    (∀ x, V.mem x σ → V.mem (V.succ x) σ) → V.mem X (V.app H σ) → V.sub τ σ

theorem lowerIn.decode
    (p : playBase G δ (V.ordered X f) τ W A) (l : Inaccessible V δ)
    (s : levels V δ L) (n : V.mem ν δ)
    (a : firstArenaRank V X δ τ)
    (oa : V.Ordinal α) (u : levels V (V.succ α) P)
    (h : lowerIn G (V.app P (V.succ α)) α (V.ordered X f) δ ν E R)
    (w : ∀ z, V.mem z E ↔ V.Map z V.omega (V.app L ν))
    (e : ∀ c z, V.mem c G.C → V.mem z E → (V.atPair N c z ↔ V.atPair R c z))
    (cells : ∀ c z, V.atPair N c z → V.mem c G.C ∧ V.Map z V.omega (V.app L ν)) :
    ∃ β, V.mem τ β ∧ V.mem (plusThree V β) α ∧
      rankFragment V V.omega V.empty δ L G.C (V.app W τ) A X f ν N β (plusThree V β) := by
  obtain ⟨β,_,v,_,y,_,η,_,b,_,Y,my,H,_,U,_,σ,_,D,_,J,_,S',_,
    rfl,rfl,rfl,rfl,bh,lv,uh,⟨q,d,r,hd,x⟩,stock,display⟩ := h
  have o := ord_mem oa bh
  have ub : V.mem β (plusThree V β) := below_top (below_top (at_top _ _))
  have ob := ord_mem o ub
  have t := lv.read u (ordinal_succ_native oa) my o
  have eq := (map_at lv.1 uh).symm
  have eq' := map_at lv.1 hd
  have sg := o.1 _ ub _ q
  have os := ord_mem ob q
  obtain ⟨H',ss⟩ := levels.exists_of_ordinal os
  have xp : V.mem X (V.app H' σ) := by
    rw [← t.agree ss o (below_top sg) (at_top _ _),eq']
    have tr : V.isTrans D := eq' ▸ t.trans o (below_top sg)
    exact tr _ (tr _ x _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))) _
      ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have ls := a.2 σ H' os ss d (fun _ m => by obtain ⟨_,u,rfl⟩ := r _ m; exact u) xp
  have qb : V.mem τ β :=
    (ord_compare p.rank ob).resolve_left (fun v => not_self (ls _ (v _ q)))
  have sub : V.sub (V.app L ν) U := by
    have b₁ := o.1 _ sg _ d
    rw [eq,← t.agree s o (below_top b₁) (below_top n)]
    exact t.mono o (at_top _ _) (o.1 _ b₁ _ n)
  obtain ⟨_,_,_,_,_,_,fr,z⟩ := sharp_actual_em_literal_frame_rows G U V.empty
  exact ⟨β,qb,bh,replyReads.restore p l s n qb ob t eq fr (display.read stock sub w e z.step) cells⟩


end IU13B2.Dyadic.InternalTree.Loom
