import IU13BMountLanding
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

variable {β θ J' : M.obj}

/-- The outer copy acts on the original collapse graph. The mark and
the two maps below are all on the displayed carriers. -/
theorem transition
    (t : SourceTables M Y κ ρ E F H K l r)
    (c : Carrier M Z κ ρ E F T₀ R₀ N G₀)
    (q : Stocked M Q) (x : Stocked M X)
    (pred : Elementary M Z Q π) (tz : M.isTrans Z) (wz : M.mem M.omega Z)
    (issuer : Elementary M Y X σ) (old : RegularCut M Y ρ J D) (wr : M.mem M.omega ρ)
    (cut : RegularCut M Y θ S L) (wt : M.mem M.omega θ) (st : M.mem (M.succ θ) Y) (kl : M.mem κ L)
    (lz : M.mem L Z) (ls : M.app π L = M.app σ L) (ks : M.app π κ = M.app σ κ)
    (z : AgreeOn M Y Z κ L)
    (same : AgreeOn M X Q (M.app σ κ) (M.app σ L))
    (ar : M.mem a ρ) (u : FixedImage M Z κ G₀ a L B)
    (room : RegularCut M Y β J' C) (wb : M.mem M.omega β) (sb : M.mem (M.succ β) Y)
    (small : ∀ V, LowTerms M Y κ L ρ E V → NoCofinalMap M Y V β)
    (sx : M.mem σ X) (sy : M.mem (M.succ ρ) Y)
    (ultra : Elementary M Z N i) (src : RegularCut M N α U A)
    (sn : M.mem (M.succ α) N) (drop : M.mem ρ α) (low : M.atPair U ρ D)
    (me : M.Map e M.omega A) (onto : M.Onto e M.omega A)
    (db : M.sub D B) (rb : M.mem ρ B)
    (agree : ∀ f d, M.mem f Y → PartialFunctionOn M κ L f d → M.app π f = M.app σ f) :
    ∃ V I T R P G, IssuerChart M Y κ L ρ E F G₀ V I B ∧
      Lifted M Q σ κ ρ E F H l r T R P G ∧
      ∀ j, Elementary M N P j →
      (∀ f b x, M.mem f Z → M.mem b ρ → M.atPair G₀ (M.ordered f b) x →
        M.atPair G (M.ordered (M.app π f) (M.app σ b)) (M.app j x)) →
      Anchored M P A e D ρ (M.app σ ρ) (M.app σ D) σ j α U ∧
      ∃ τ k, M.mem τ P ∧ M.Map τ D (M.app σ D) ∧ M.sub τ σ ∧
        Elementary M A (M.app j A) k ∧ M.sub τ k ∧ M.app k ρ = M.app σ ρ ∧
        (∀ x, M.mem x A → M.app k x = M.app j x) ∧
        ∀ F', M.mem F' P → Elementary M A (M.app j A) F' → M.sub τ F' →
          M.app F' ρ = M.app σ ρ →
          ∃ Y' X' j' s, Next M (M.app j A) (M.app σ D) (M.app σ ρ) F' Y' X' j' A s e D ρ σ ∧
            ∀ f, M.mem f P → M.Map f (M.app σ ρ) Y' → M.Onto f (M.app σ ρ) Y' → M.mem X' X := by
  have ty := old.hist.trans
  have wy := ty _ t.supp _ wr
  have y := x.toLocal.down issuer ty wy
  have o := q.toLocal.down pred tz wz
  have by' := (bounds_transfer issuer ty x.trans wy).mpr x.bounds
  have bz := (bounds_transfer pred tz q.trans wz).mpr q.bounds
  have kz := tz _ lz _ kl
  have kq := ks ▸ (pred.1.2 _ kz).1
  have lq := ls ▸ (pred.1.2 _ lz).1
  have tr := cut.hist.transitive (at_top _ _) cut.top
  obtain ⟨V,I,w⟩ := t.cofinal_chart c o bz kz lz y by' cut.inner tr z (tr _ kl) ar u room wb small
  have sub := issuer.map_trans x.trans cut.inner tr _ ((issuer.mem_iff t.crit cut.inner).mpr kl)
  obtain ⟨T,R,P,G,m⟩ := t.lift q x ty issuer wr kq same sub
  refine ⟨V,I,T,R,P,G,w,m,?_⟩
  intro j outer copy
  have h := join_copy t c q x pred tz wz issuer old wr cut.inner tr lz z same sx sy ultra src sn drop low
    me onto db rb agree w m kq lq outer copy
  obtain ⟨τ,k,tp,_,mt,ts,ek,tk,rk,eq,_⟩ := h.anchor
  refine ⟨h,τ,k,tp,mt,ts,ek,tk,rk,eq,?_⟩
  intro F' fp ef tf mark
  obtain ⟨Y',X',j',s,next⟩ := h.next src outer sn drop low x issuer old wr sy mt ts fp ef tf mark
  exact ⟨_,_,_,_,next,fun _ fq mf of' => m.landing q x issuer ty wr t w same cut wt st kl lq
    room wb sb (small _ w.terms) h next fq mf of'⟩
end IU13B1.Neeman
