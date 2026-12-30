import IU13BMountBankStock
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

variable {β θ J' f H' : M.obj}

/-- One shifted successor with both constant arrows and the original
representative square. The next stage supplies the same choice law for
all later domains that are small in the original higher structure. -/
theorem prepared_successor {N₀ α₀ : M.obj}
    (t : SourceTables M Y κ ρ E F H K l r)
    (c : Carrier M Z κ ρ E F T₀ R₀ N G₀)
    (pre : Bank.Prepared M N₀ α₀ Z Q π) (x : Stocked M X)
    (domain : NoCofinalMap M N₀ κ α₀)
    (issuer : Elementary M Y X σ) (old : RegularCut M Y ρ J D) (wr : M.mem M.omega ρ)
    (cut : RegularCut M Y θ S L) (wt : M.mem M.omega θ) (st : M.mem (M.succ θ) Y) (kl : M.mem κ L)
    (cutZ : RegularCut M Z θ H' L) (sz : M.mem (M.succ θ) Z)
    (kt : M.mem κ θ) (ls : M.app π L = M.app σ L) (fix : ∀ x, M.mem x L → M.app π x = M.app σ x)
    (z : AgreeOn M Y Z κ L)
    (same : AgreeOn M X Q (M.app σ κ) (M.app σ L))

    (room : RegularCut M Y β J' C) (wb : M.mem M.omega β) (sb : M.mem (M.succ β) Y)
    (tall : Capacity.Limit M Y β) (tb : M.mem θ β) (rb : M.mem ρ β)
    (sx : M.mem σ X) (sy : M.mem (M.succ ρ) Y)
    (src : RegularCut M N α U A)
    (sn : M.mem (M.succ α) N) (drop : M.mem ρ α) (low : M.atPair U ρ D)
    (me : M.Map e M.omega A) (onto : M.Onto e M.omega A)
    (v : Capacity.Limit M N ρ)
    (reg : NoCofinalMap M Y κ θ) :
    ∃ i V I T R P G, Elementary M Z N i ∧ Constants M Z κ G₀ M.omega N i ∧
       IssuerChart M Y κ L ρ E F G₀ V I (M.app i L) ∧
      Lifted M Q σ κ ρ E F H l r T R P G ∧
      ∃ j j₀, OnTerms M Z N P ρ π σ G₀ G j ∧ Elementary M N P j ∧
      Elementary M Q P j₀ ∧ Constants M Q (M.app σ κ) G (M.app σ M.omega) P j₀ ∧
      (∀ b, M.mem b Z → M.app j (M.app i b) = M.app j₀ (M.app π b)) ∧
      Anchored M P A e D ρ (M.app σ ρ) (M.app σ D) σ j α U ∧
      ∃ τ k, M.mem τ P ∧ M.Map τ D (M.app σ D) ∧ M.sub τ σ ∧
        Elementary M A (M.app j A) k ∧ M.sub τ k ∧ M.app k ρ = M.app σ ρ ∧
        (∀ x, M.mem x A → M.app k x = M.app j x) ∧
        M.mem k P ∧
        ∃ Y' X' j' s, Next M (M.app j A) (M.app σ D) (M.app σ ρ) k Y' X' j' A s e D ρ σ ∧
            Bank.Prepared M N α A X' s ∧ M.mem X' X ∧ M.mem Y' P ∧
            ∃ d, M.mem d P ∧ M.Map d (M.app σ ρ) Y' ∧ M.Onto d (M.app σ ρ) Y' := by
  have pred := pre.arrow
  have q := pre.stock
  have tz := cutZ.hist.trans
  have wz := tz _ cutZ.hist.height _ wt
  have ty := old.hist.trans
  have wy := ty _ t.supp _ wr
  have y := x.toLocal.down issuer ty wy
  have o := q.toLocal.down pred tz wz
  have bz := (bounds_transfer pred tz q.trans wz).mpr q.bounds
  have d : Transfer M Y X Z Q π σ κ ρ E F θ S L :=
    ⟨o,y,q.toLocal,x.toLocal,bz,pred,issuer,cut,wt,tz _ cutZ.inner,kl,t.supp,t.unary,t.binary,fix⟩
  have a := t.plane c o bz (d.common _ kl) y z (cut.hist.transitive (at_top _ _) cut.top _ kl)
  have dec := t.coordinates.agrees z (cut.hist.transitive (at_top _ _) cut.top _ kl)
  have sel := pre.choose _ (d.common _ kl) domain
  have sel₀ := Bank.select_down o q.toLocal pred (d.common _ kl) sel
  rw [fix _ kl] at sel
  obtain ⟨i,co⟩ := a.constants wr
  have ultra := Los.elementary a dec sel₀ wr co
  obtain ⟨V,I,T,R,P,G,w,m,go⟩ := step_at_limits t c q x pred tz wz issuer old wr cut wt st kl
    cutZ sz kt ls (fix _ kl) z same co.values room wb sb tall tb rb sx sy ultra src sn drop low me onto v
    (fun _ _ fy h => fix _ (cut.partial_graph y wt kl reg fy h))
  obtain ⟨j,jm⟩ := d.on_terms a m

  have lp := m.plane q (fix _ kl ▸ (pred.1.2 _ (d.common _ kl)).1)
  have el := d.elementary_shift cutZ t.domains a dec lp m.codes wr sel₀ sel jm
  have ar := (issuer.mem_iff wy t.supp).mpr wr
  obtain ⟨j₀,co'⟩ := lp.constants ar
  have el' := Los.elementary lp m.codes sel ar co'
  obtain ⟨anch,τ,k,τp,τm,ts,ek,tk,mark,fit,kp,Y',X',j',s,nt,inX,inP,enum⟩ := go j el jm.read
  have wα := src.hist.ord.1 _ drop _ wr
  have later := Bank.later src wα sn el anch.closed.toLocal nt fit
  exact ⟨_,_,_,_,_,_,_,ultra,co,w,m,_,_,jm,el,el',co',d.constant_square m q jm wr co co',
    anch,_,_,τp,τm,ts,ek,tk,mark,fit,kp,_,_,_,_,nt,later,inX,inP,enum⟩
end IU13B1.Neeman
