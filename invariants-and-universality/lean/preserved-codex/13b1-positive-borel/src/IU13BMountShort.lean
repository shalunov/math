import IU13BMountLimit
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
theorem return_from_constants
    (t : SourceTables M Y κ ρ E F H K l r)
    (c : Carrier M Z κ ρ E F T₀ R₀ N G₀)
    (q : Stocked M Q) (x : Stocked M X)
    (pred : Elementary M Z Q π) (tz : M.isTrans Z) (wz : M.mem M.omega Z)
    (issuer : Elementary M Y X σ) (old : RegularCut M Y ρ J D) (wr : M.mem M.omega ρ)
    (cut : RegularCut M Y θ S L) (wt : M.mem M.omega θ) (st : M.mem (M.succ θ) Y) (kl : M.mem κ L)
    (cutZ : RegularCut M Z θ H' L) (sz : M.mem (M.succ θ) Z)
    (kt : M.mem κ θ) (ls : M.app π L = M.app σ L) (ks : M.app π κ = M.app σ κ)
    (z : AgreeOn M Y Z κ L)
    (same : AgreeOn M X Q (M.app σ κ) (M.app σ L))
    (constants : ∀ b, M.mem b Z → FixedImage M Z κ G₀ M.omega b (M.app i b))
    (room : RegularCut M Y β J' C) (wb : M.mem M.omega β) (sb : M.mem (M.succ β) Y)
    (small : ∀ V, LowTerms M Y κ L ρ E V → NoCofinalMap M Y V β)
    (sx : M.mem σ X) (sy : M.mem (M.succ ρ) Y)
    (ultra : Elementary M Z N i) (src : RegularCut M N α U A)
    (sn : M.mem (M.succ α) N) (drop : M.mem ρ α) (low : M.atPair U ρ D)
    (me : M.Map e M.omega A) (onto : M.Onto e M.omega A)
    (v : Capacity.Limit M N ρ)
    (agree : ∀ f d, M.mem f Y → PartialFunctionOn M κ L f d → M.app π f = M.app σ f) :
    ∃ V I T R P G, IssuerChart M Y κ L ρ E F G₀ V I (M.app i L) ∧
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
  have o := q.toLocal.down pred tz wz
  have bz := (bounds_transfer pred tz q.trans wz).mpr q.bounds
  have ty := old.hist.trans
  have y := x.toLocal.down issuer ty (ty _ t.supp _ wr)
  have kz := tz _ cutZ.hist.height _ kt
  have p := t.plane c o bz kz y z (cut.hist.transitive (at_top _ _) cut.top _ kl)
  obtain ⟨d,dz,md,hd⟩ := o.choice (fun _ _ x y => y = x) (equal M 5 4)
    _ kz _ kz _ kz (fun x h => ⟨x,h,rfl⟩)
  have m : M.Map d κ Z := ⟨md.1,fun _ h => ⟨tz _ kz _ (md.2 _ h).1,(md.2 _ h).2⟩⟩
  have sub : M.sub ρ (M.app i κ) := by
    intro b br
    have u := p.into_fixed wr (constants _ kz) (p.total dz m br) m (fun _ h => (md.2 _ h).1)
    rwa [p.seed_value t.normal dz md hd _ br] at u
  have ok := ultra.map_ordinal src.hist.trans kz (ord_mem cutZ.hist.ord kt)
  have short : ρ = M.app i κ ∨ M.mem ρ (M.app i κ) := by
    by_cases eq : M.sub (M.app i κ) ρ
    · exact .inl (M.laws.ext _ _ fun x => ⟨sub x,eq x⟩)
    exact .inr (Capacity.initial_mem ok old.hist.ord.1 sub eq)
  exact return_from_limit t c q x pred tz wz issuer old wr cut wt st kl cutZ sz kt ls ks
    z same wr (constants _ cutZ.inner) room wb sb small sx sy ultra src sn drop low me onto short v agree
end IU13B1.Neeman
