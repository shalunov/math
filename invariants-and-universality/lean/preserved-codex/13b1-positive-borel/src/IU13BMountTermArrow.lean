import IU13BMountSmallGraph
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

/-- The outer copy acts on the original collapse graph. The mark and
the two maps below are all on the displayed carriers. -/
theorem actual_comparison
    (t : SourceTables M Y κ ρ E F H K l r)
    (c : Carrier M Z κ ρ E F T₀ R₀ N G₀)
    (q : Stocked M Q) (x : Stocked M X)
    (pred : Elementary M Z Q π) (tz : M.isTrans Z) (wz : M.mem M.omega Z)
    (issuer : Elementary M Y X σ) (old : RegularCut M Y ρ J D) (wr : M.mem M.omega ρ)
    (cut : RegularCut M Y θ S L) (wt : M.mem M.omega θ) (st : M.mem (M.succ θ) Y) (kl : M.mem κ L)
    (cutZ : RegularCut M Z θ H' L) (sz : M.mem (M.succ θ) Z)
    (kt : M.mem κ θ) (ls : M.app π L = M.app σ L) (fix : ∀ x, M.mem x L → M.app π x = M.app σ x)
    (z : AgreeOn M Y Z κ L)
    (same : AgreeOn M X Q (M.app σ κ) (M.app σ L))
    (constants : ∀ b, M.mem b Z → FixedImage M Z κ G₀ M.omega b (M.app i b))
    (room : RegularCut M Y β J' C) (wb : M.mem M.omega β) (sb : M.mem (M.succ β) Y)
    (tall : Capacity.Limit M Y β) (tb : M.mem θ β) (rb : M.mem ρ β)
    (sx : M.mem σ X) (sy : M.mem (M.succ ρ) Y)
    (ultra : Elementary M Z N i) (src : RegularCut M N α U A)
    (sn : M.mem (M.succ α) N) (drop : M.mem ρ α) (low : M.atPair U ρ D)
    (me : M.Map e M.omega A) (onto : M.Onto e M.omega A)
    (v : Capacity.Limit M N ρ)
    (reg : NoCofinalMap M Y κ θ) :
    ∃ V I T R P G, IssuerChart M Y κ L ρ E F G₀ V I (M.app i L) ∧
      Lifted M Q σ κ ρ E F H l r T R P G ∧
      ∃ j W, OnTerms M Z N P ρ π σ G₀ G j ∧ RangeOf M j N W ∧
      (Witnesses M P W →
      Anchored M P A e D ρ (M.app σ ρ) (M.app σ D) σ j α U ∧
      ∃ τ k, M.mem τ P ∧ M.Map τ D (M.app σ D) ∧ M.sub τ σ ∧
        Elementary M A (M.app j A) k ∧ M.sub τ k ∧ M.app k ρ = M.app σ ρ ∧
        (∀ x, M.mem x A → M.app k x = M.app j x) ∧
        M.mem k P ∧
        ∃ Y' X' j' s, Next M (M.app j A) (M.app σ D) (M.app σ ρ) k Y' X' j' A s e D ρ σ ∧
            M.mem X' X ∧ M.mem Y' P ∧
            ∃ d, M.mem d P ∧ M.Map d (M.app σ ρ) Y' ∧ M.Onto d (M.app σ ρ) Y') := by
  have ty := old.hist.trans
  have wy := ty _ t.supp _ wr
  have y := x.toLocal.down issuer ty wy
  have o := q.toLocal.down pred tz wz
  have bz := (bounds_transfer pred tz q.trans wz).mpr q.bounds
  have d : Transfer M Y X Z Q π σ κ ρ E F θ S L :=
    ⟨o,y,q.toLocal,x.toLocal,bz,pred,issuer,cut,wt,tz _ cutZ.inner,kl,t.supp,t.unary,t.binary,fix⟩
  have a := t.plane c o bz (d.common _ kl) y z (cut.hist.transitive (at_top _ _) cut.top _ kl)
  obtain ⟨V,I,T,R,P,G,w,m,go⟩ := step_at_limits t c q x pred tz wz issuer old wr cut wt st kl
    cutZ sz kt ls (fix _ kl) z same constants room wb sb tall tb rb sx sy ultra src sn drop low me onto v
    (fun _ _ fy h => fix _ (cut.partial_graph y wt kl reg fy h))
  obtain ⟨j,jm⟩ := d.on_terms a m
  obtain ⟨W,k⟩ := M.cut P (push N (M.env j)) (fun s =>
    ∃ y, M.mem y (s 1) ∧ M.atPair (s 2) y (s 0)) (by sets16410)
  change ∀ x, M.mem x W ↔ M.mem x P ∧ ∃ y, M.mem y N ∧ M.atPair j y x at k
  have r : RangeOf M j N W := by
    intro t
    rw [k]
    constructor
    · rintro ⟨_,y,yn,h⟩
      exact ⟨y,yn,map_at jm.map h⟩
    rintro ⟨y,yn,rfl⟩
    exact ⟨(jm.map.2 _ yn).1,y,yn,(jm.map.2 _ yn).2⟩
  exact ⟨_,_,_,_,_,_,w,m,j,W,jm,r,fun h => go j (jm.elementary_from_range r h) jm.read⟩
end IU13B1.Neeman
