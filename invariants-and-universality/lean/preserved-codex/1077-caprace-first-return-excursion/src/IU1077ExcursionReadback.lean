import IU1077ExcursionReach
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

theorem bank_permutation :
    (∀ i : D.Occ, D.B (D.B i) = i ∧ D.B.symm i = D.B i ∧
      (D.B i = i ↔ D.FreeOcc i) ∧ (D.B i = i ↔ ∃! a, i = D.site a) ∧
      (D.B i ≠ i ↔ D.StemOcc i) ∧ (D.bankMate i = some (D.B i) ↔ D.StemOcc i)) ∧
    (∀ i j : D.Occ, D.bankMate i = some j → D.B i = j ∧ D.B j = i ∧ i ≠ j ∧
      D.Stroke .bank i j ∧ D.StemOcc i ∧ D.StemOcc j) ∧
    (∀ i : D.Occ, D.J i = D.B (D.rawMate i) ∧ D.J.symm i = D.rawMate (D.B i)) :=
  ⟨fun i => ⟨D.bankAction_twice i,rfl,D.B_free i,(D.B_fixed i).trans (D.bank_none i),
    D.B_stem i,D.B_lookup i⟩,fun _ _ h => D.B_some h,D.J_read⟩

theorem positive_first_return (a : D.Address) :
    let w := D.returnWord a
    let n := D.bankHops a
    let m := D.returnIndex a
    D.Chain (D.site a) w (D.site (D.pair a)) ∧
    D.Follows (D.site a) w (D.site (D.pair a)) ∧
    (D.site a :: w.map Prod.snd).Nodup ∧ w.map Prod.fst = colours n ∧
    w.length = 2*n+1 ∧ (w.map Prod.fst).countP isRaw = m ∧
    (w.map Prod.fst).countP (fun c => !isRaw c) = n ∧
    m = n+1 ∧ 0 < m ∧ 2*m ≤ D.ports.length ∧
    (D.J : D.Occ → D.Occ)^[m] (D.site a) = D.site (D.pair a) ∧
    (∀ k : ℕ, 0 < k → k < m →
      D.StemOcc ((D.J : D.Occ → D.Occ)^[k] (D.site a)) ∧
      ¬ D.FreeOcc ((D.J : D.Occ → D.Occ)^[k] (D.site a))) ∧
    (∀ b : D.Address, ∀ t : ℕ, D.FirstHit a b t ↔ b = D.pair a ∧ t = m) ∧
    (∀ b : D.Address, D.FirstHit a b 1 ↔ D.Stroke .raw (D.site a) (D.site b)) ∧
    (n = 0 ↔ D.rawMate (D.site a) = D.site (D.pair a)) := by
  obtain ⟨p,c,l,nd,_⟩ := D.returnWord_read a
  obtain ⟨nr,nb,e,pos,bd⟩ := D.returnIndex_counts a
  exact ⟨D.returnChain a,p,nd,c,l,nr,nb,e,pos,bd,D.stage_exit a,D.stage_early a,
    D.firstHit_iff a,D.firstHit_one a,D.immediate_iff a⟩

theorem occurrence_excursion (a : D.Address) :
    let m := D.returnIndex a
    let q := D.itinerary a
    D.CertifiedExcursion a (D.rho a) m q ∧ q 0 = D.site a ∧
    q (Fin.last (2*m)) = D.site (D.rho a) ∧
    (∀ i j : Fin (2*m+1), j.val = i.val+1 → D.OccurrenceMove (q i) (q j)) ∧
    Relation.ReflTransGen D.OccurrenceMove (D.site a) (D.site (D.rho a)) ∧
    (∀ k : ℕ, ∀ hk : k < m,
      let u := q ⟨2*k,by omega⟩
      let t := q ⟨2*k+1,by omega⟩
      let v := q ⟨2*(k+1),by omega⟩
      u = D.stage a k ∧ t = D.T u ∧ D.normalBefore t = D.normalBefore v ∧
        D.OccurrenceMove u t ∧ D.OccurrenceMove t v) ∧
    (∀ b : D.Address, ∀ t : ℕ,
      (∃ s : Fin (2*t+1) → D.Occ, D.CertifiedExcursion a b t s) ↔ b = D.rho a ∧ t = m) ∧
    (∀ b : D.Address, ∀ t : ℕ,
      (∃! s : Fin (2*t+1) → D.Occ, D.CertifiedExcursion a b t s) ↔ b = D.rho a ∧ t = m) := by
  have h := D.canonical_excursion a
  obtain ⟨start,finish,adj,reach,_⟩ := h.read
  exact ⟨h,start,finish,adj,reach,D.itinerary_turn a,D.excursion_iff a,D.certified_iff a⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
