import IU13BMountNearRegister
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

variable {h' g' : M.obj}

theorem place_on_image
    (stable : Stable a₁) (names : ExactNames e₁) (cf : M.Cofinality θ θ)
    (delay : Current.Delay M D S Γ Tree)
    (lw : M.mem l M.omega) (am : M.Map A l Γ)
    (gm : M.Map g M.omega (M.app Tower (triple M νL))) (tu : NativeRule6Tuple M Tree A l νL g)
    (gt : Loom.typeTruth M (M.app e₁.lang w) (M.app a₁.sats (triple M νL)) g (M.app e₁.payload w))
    (ht : M.mem (triple M νL) (M.succ θ))
    (kw : M.mem k M.omega) (sm : M.Map s k M.two) (tm : M.Map t k M.omega)
    (ut : M.mem u e₁.atoms.types) (ud : M.atPair e₁.atoms.domain u d)
    (ua : M.atPair e₁.atoms.arity u (M.succ (M.succ k))) (node : e₁.atoms.node u s t)
    (cr : Crossing e₁ w u (M.succ (M.succ l)) (M.succ (M.succ k)) (triple M β) (M.succ β) args σ g' h')
    (db : M.mem δ β) (ind : Indexed M k h') (last : M.app h' (M.succ k) = β)
    (env : Envelope a₁ α ρ τ T j f (takeAlong a₁ Tree Γ A Z) μ V P' f')
    (reg : Regional M δ W (M.app Tower θ) P τ ρ f)
    (ad : M.mem α δ) (dr : M.mem d ρ) (ur : M.mem u (M.app W ρ))
    (pad : NativePaddedDcpPrefix M (M.app Tower (M.succ (M.succ β))) M.omega M.empty (M.succ (M.succ l)) g' a)
    (lang : LanguageRow a₁ (M.succ (M.succ l)) τ (M.app e₁.lang w))
    (truth : Loom.typeTruth M (M.app e₁.lang w) (M.app a₁.sats (M.succ (M.succ β))) a x)
    (small : M.mem x (M.power (M.app W α)))
    (test : ReadsUntil a₁ (M.succ (M.succ β)) (M.succ (M.succ l)) ρ a (M.app e₁.lang w)
      x (M.app e₁.payload w) J f') :
    M.mem Z (M.app V μ) ∧ Entered e₁ f' d (M.succ k) u ∧
      ShiftNode e₁ f' Γ k s t A u := by
  have pw := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ lw)
  have td := reg.inc.1.1.1 _ reg.small _ reg.past
  have kt := fixed_key stable td reg.strong kw
  have cap := below_top (below_le a₁.ord cr.oldLevel (at_top _ _))
  have dh := below_top (below_top db)
  obtain ⟨c,low⟩ := compile a₁ pw
  obtain ⟨r,high⟩ := upper a₁ pw
  obtain ⟨R,col⟩ := make_column M (M.app W τ) c (M.app a₁.enc M.empty) (key a₁ k) x
  have up := old_column low high td reg.strong kt cr.oldLevel dh cr.fm pad lang truth cr.oldTruth col
  obtain ⟨m,marked,hit⟩ := (e₁.auth u s t).mp node
  have law := base_law (e := e₁) delay lw am gm tu ht kw sm tm marked td reg.strong kt gt high up
  obtain ⟨rx,entry⟩ := image_column env reg ad low.1 kt ur small test col
  have kd := Rule5.rank_limit_closed_ordered a₁.stages a₁.inc.1.1 (Rule5.inaccessible_no_last_rank a₁.inc)
    (key_small a₁ kw) (e₁.sub _ ut)
  have val := forward cr ut ud ua db kw ind last reg.small reg.reg dr pad
  have shape := names _ _ _ ut ud ua
  rw [←shape] at val
  have ur' := entry.mpr ((low.2 _ cap dh _ kd _ pad.1).mpr val)
  have bound := env.holds reg cf (reg.enter cf dr (M.laws.infinity.1.2 _ kw) ut ur shape)
  obtain ⟨held,step⟩ := lift_node env reg cf kw marked law rx ur' bound hit
  exact ⟨held,bound,step⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
