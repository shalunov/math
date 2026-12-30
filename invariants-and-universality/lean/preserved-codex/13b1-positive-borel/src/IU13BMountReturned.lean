import IU13BMountSizedNext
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

variable {β θ J' f : M.obj}

/-- The outer copy acts on the original collapse graph. The mark and
the two maps below are all on the displayed carriers. -/
theorem returned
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
    (dB : M.mem D B) (fB : M.mem f B) (fm : M.Map f ρ D) (fo : M.Onto f ρ D)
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
            M.mem X' X ∧ M.mem Y' P ∧
            ∃ d, M.mem d P ∧ M.Map d (M.app σ ρ) Y' ∧ M.Onto d (M.app σ ρ) Y' := by
  obtain ⟨V,I,T,R,P,G,w,m,h⟩ := transition t c q x pred tz wz issuer old wr cut wt st kl lz ls ks
    z same ar u room wb sb small sx sy ultra src sn drop low me onto db rb agree
  have ty := old.hist.trans
  have lq := ls ▸ (pred.1.2 _ lz).1
  obtain ⟨dp,fp,mf,of'⟩ := m.enumeration q x issuer ty wr t w same cut kl lq dB fB fm fo
  refine ⟨V,I,T,R,P,G,w,m,?_⟩
  intro j outer copy
  obtain ⟨sel,τ,k,tp,mt,ts,ek,tk,rk,eq,_⟩ := h _ outer copy
  refine ⟨sel,τ,k,tp,mt,ts,ek,tk,rk,eq,?_⟩
  intro F' f'p ef tf mark
  obtain ⟨Y',X',j',s,next,yp,d,d'p,dm,do'⟩ :=
    sel.sized_next src outer sn drop low x issuer old wr sy dp fp mf of' mt ts f'p ef tf mark
  have xx := m.landing q x issuer ty wr t w same cut wt st kl lq room wb sb (small _ w.terms) sel next d'p dm do'
  exact ⟨_,_,_,_,next,xx,yp,d,d'p,dm,do'⟩
end IU13B1.Neeman
