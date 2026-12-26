import IU822OpenLookup

/-!
One oracle on an internal domain of continuity of the winning records.
At the index pairing an output position with a history code, the two
columns certify that a bit is forced and give its value. An empty relative
cylinder needs no special rule because every actual query has a center.
-/
namespace IU822Internal
open FirstOrder FirstOrder.Language Code Oracle StrategyCoding DiagProb
universe u
variable {M : Type u} [L.Structure M]

def pieceContinuous (D R : M) : Prop :=
  ∀ r w, mem r D → app R r w → ∀ i, nat i →
    ∃ n, nat n ∧ ∀ t y, mem t D → agrees t r n → app R t y →
      ∀ b, app w i b ↔ app y i b

namespace Piece

def forces (D R i k b : M) : Prop :=
  ∀ t y n, mem t D → app R t y → prefixCode t n k → app y i b

def cell (D R v b : M) : Prop :=
  bit b ∧ ∃ i k, pairCode i k v ∧ forces D R i k b

def valid (D R v : M) : Prop := ∃ b, cell D R v b

def zeroCell (D R v : M) : Prop := ∃ b, cell D R v b ∧ zero b

def flag (S i b : M) : Prop := bit b ∧ (zero b ↔ mem i S)

variable {α : Type}

theorem dforces (D R i k b : α) :
    Expressible (M := M) (fun v => forces (v D) (v R) (v i) (v k) (v b)) :=
  dall (dall (dall (dimp
    (dmem (.inl (.inl (.inr ()))) (.inl (.inl (.inl D))))
    (dimp (dapp (.inl (.inl (.inl R))) (.inl (.inl (.inr ()))) (.inl (.inr ())))
      (dimp (dprefixCode (.inl (.inl (.inr ()))) (.inr ()) (.inl (.inl (.inl k))))
        (dapp (.inl (.inr ())) (.inl (.inl (.inl i))) (.inl (.inl (.inl b)))))))))

theorem dcell (D R v b : α) :
    Expressible (M := M) (fun a => cell (a D) (a R) (a v) (a b)) :=
  dand (dbit b) (dex (dex (dand
    (dpairCode (.inl (.inr ())) (.inr ()) (.inl (.inl v)))
    (dforces (.inl (.inl D)) (.inl (.inl R)) (.inl (.inr ())) (.inr ()) (.inl (.inl b))))))

theorem dvalid (D R v : α) :
    Expressible (M := M) (fun a => valid (a D) (a R) (a v)) :=
  dex (dcell (.inl D) (.inl R) (.inl v) (.inr ()))

theorem dzeroCell (D R v : α) :
    Expressible (M := M) (fun a => zeroCell (a D) (a R) (a v)) :=
  dex (dand (dcell (.inl D) (.inl R) (.inl v) (.inr ())) (dzero (.inr ())))

theorem dflagPair (S i p : α) :
    Expressible (M := M) (fun a => ∃ b, orderedPair (a p) (a i) b ∧ flag (a S) (a i) b) :=
  dex (dand (dorderedPair (.inl p) (.inl i) (.inr ()))
    (dand (dbit (.inr ())) (diff (dzero (.inr ())) (dmem (.inl i) (.inl S)))))

theorem encode (h : M ⊨ zf) {P : Set M} (hd : (Set.univ : Set M).Definable₁ L P) :
    ∃ t, binary t ∧ ∀ i, nat i → ∀ b, app t i b ↔ bit b ∧ (zero b ↔ i ∈ P) := by
  obtain ⟨w, hw⟩ := zf_omega h
  obtain ⟨T, ht⟩ := zf_isTwo h
  obtain ⟨S, hs⟩ := zf_separation h w hd
  have hf : (Set.univ : Set M).Definable₂ L
      {p | ∃ b, orderedPair p.2 p.1 b ∧ flag S p.1 b} :=
    parameters (M := M) (n := 1) (k := 2)
      (dflagPair (α := Fin 1 ⊕ Fin 2) (.inl 0) (.inr 0) (.inr 1)) ![S]
  have total (i : M) (_ : mem i w) : ∃! b, flag S i b := by
    obtain ⟨z, hz⟩ := zf_empty h
    have hy : ∃ b, flag S i b := by
      by_cases hi : mem i S
      · exact ⟨z, .inl hz, fun _ => hi, fun _ => hz⟩
      · obtain ⟨o, ho⟩ := zf_succ h z
        exact ⟨o, .inr ⟨z, hz, ho⟩, fun he => (he z ho.self).elim, fun hm => (hi hm).elim⟩
    obtain ⟨b, hb⟩ := hy
    exact ⟨b, hb, fun _ hc => bit.eq h hc.1 hb.1 (hc.2.trans hb.2.symm)⟩
  obtain ⟨t, gt, et⟩ := CodeChoice.replaceGraph h w T (flag S) hf total
    (fun _ b _ hb => (ht b).mpr hb.1)
  refine ⟨t, ⟨w, T, hw, ht, gt⟩, fun i hi b => ?_⟩
  have hmw := (hw.mem_iff i).mpr hi
  have eq : mem i S ↔ i ∈ P := (hs i).trans ⟨And.right, fun hp => ⟨hmw, hp⟩⟩
  exact (et i b hmw).trans (and_congr Iff.rfl (iff_congr Iff.rfl eq))

def table (D R c : M) : Prop :=
  binary c ∧ ∀ v e o, add v v e → succ e o → ∀ b,
    (app c e b ↔ bit b ∧ (zero b ↔ valid D R v)) ∧
    (app c o b ↔ bit b ∧ (zero b ↔ zeroCell D R v))

theorem makeTable (h : M ⊨ zf) (D R : M) : ∃ c, table D R c := by
  have hd : (Set.univ : Set M).Definable₁ L {v | valid D R v} :=
    parameters (M := M) (n := 2) (k := 1)
      (dvalid (α := Fin 2 ⊕ Fin 1) (.inl 0) (.inl 1) (.inr 0)) ![D,R]
  have hd' : (Set.univ : Set M).Definable₁ L {v | zeroCell D R v} :=
    parameters (M := M) (n := 2) (k := 1)
      (dzeroCell (α := Fin 2 ⊕ Fin 1) (.inl 0) (.inl 1) (.inr 0)) ![D,R]
  obtain ⟨a, ha, ra⟩ := encode h hd
  obtain ⟨b, hb, rb⟩ := encode h hd'
  obtain ⟨c, hc⟩ := zf_interleave h ha hb
  refine ⟨c, hc.1, fun v e o he ho t => ?_⟩
  obtain ⟨e', o', he', ho', read⟩ := hc.2.2.2 v he.nat.1
  have ee := zf_add_unique h he' he
  subst e'
  have eo := zf_succ_unique h ho' ho
  subst o'
  exact ⟨(read t).1.trans (ra v he.nat.1 t), (read t).2.trans (rb v he.nat.1 t)⟩

theorem prefix_agrees (h : M ⊨ zf) {t r m n k : M}
    (ht : prefixCode t m k) (hr : prefixCode r n k) : agrees t r n := by
  obtain ⟨p, hp, ep⟩ := ht
  obtain ⟨q, hq, eq⟩ := hr
  have e := ep.inj h eq
  subst p
  have em := history_length h hp.1 hq.1
  subst m
  exact fun i hi b => (hp.2 i hi b).symm.trans (hq.2 i hi b)

theorem cell_sound (h : M ⊨ zf) {D R v i k b r w n : M} (hr : mem r D)
    (hw : app R r w) (hc : prefixCode r n k) (hp : pairCode i k v) (hv : cell D R v b) :
    app w i b := by
  obtain ⟨_, i', k', hp', hf⟩ := hv
  obtain ⟨rfl, rfl⟩ := hp.inj h hp'
  exact hf r w n hr hw hc

theorem cell_zero (h : M ⊨ zf) {D R v i k b r w n : M} (hr : mem r D)
    (hw : app R r w) (hb : binary w) (hc : prefixCode r n k)
    (hp : pairCode i k v) (hv : cell D R v b) :
    zero b ↔ zeroCell D R v := by
  refine ⟨fun hz => ⟨b, hv, hz⟩, ?_⟩
  rintro ⟨u, hu, hz⟩
  obtain ⟨_, _, _, _, gw⟩ := hb
  have eu := app_unique gw (cell_sound h hr hw hc hp hu) (cell_sound h hr hw hc hp hv)
  exact eu ▸ hz

theorem hit_sound (h : M ⊨ zf) {D R c r w : M} (hc : table D R c)
    (hr : mem r D) (hw : app R r w) (hb : binary w) :
    ∀ i b, openHit c r i b → app w i b := by
  rintro i b ⟨n, p, k, v, e, o, z, _, hp, hk, hv, he, ho, hz, hz', hb'⟩
  have hcode : prefixCode r n k := ⟨p, hp, hk⟩
  obtain ⟨u, hu⟩ := (((hc.2 v e o he ho z).1.mp hz').2).mp hz
  obtain ⟨hbit, hzero⟩ := (hc.2 v e o he ho b).2.mp hb'
  have heq := bit.eq h hu.1 hbit ((cell_zero h hr hw hb hcode hv hu).trans hzero.symm)
  exact heq ▸ cell_sound h hr hw hcode hv hu

theorem hit_total (h : M ⊨ zf) {D R c r w : M} (hc : table D R c)
    (hcont : pieceContinuous D R) (hr : mem r D) (hrb : binary r)
    (hw : app R r w) (hb : binary w) : ∀ i, nat i → ∃ b, openHit c r i b := by
  intro i hi
  obtain ⟨n, hn, hloc⟩ := hcont r w hr hw i hi
  obtain ⟨p, hp, _⟩ := zf_playPrefix h (hrb.baire h) hn
  obtain ⟨k, hk, _⟩ := enc_total h hp.1
  have hcode : prefixCode r n k := ⟨p, hp, hk⟩
  obtain ⟨v, hv⟩ := pairCode_total h hi hk.nat
  obtain ⟨e, he⟩ := zf_add h hv.2.2.1 hv.2.2.1
  obtain ⟨o, ho⟩ := zf_succ h e
  obtain ⟨z, hz⟩ := zf_empty h
  obtain ⟨b, hbit, hread⟩ : ∃ b, bit b ∧ app w i b := by
    obtain ⟨_, _, hW, hT, gw⟩ := hb
    obtain ⟨b, hread, _⟩ := gw.2 i ((hW.mem_iff i).mpr hi)
    exact ⟨b, (hT b).mp (app_typed gw hread).2, hread⟩
  have hcell : cell D R v b := by
    refine ⟨hbit, i, k, hv, fun t y _ ht hy htcode => ?_⟩
    exact (hloc t y ht (prefix_agrees h htcode hcode) hy b).mp hread
  exact ⟨b, n, p, k, v, e, o, z, hn, hp, hk, hv, he, ho, hz,
    (hc.2 v e o he ho z).1.mpr ⟨.inl hz, fun _ => ⟨b, hcell⟩, fun _ => hz⟩,
    (hc.2 v e o he ho b).2.mpr ⟨hbit, cell_zero h hr hw hb hcode hv hcell⟩⟩

end Piece

/-- Continuity relative to the piece has a membership-language realization. -/
theorem Code.dpieceContinuous {α : Type} (D R : α) :
    Expressible (M := M) (fun v => pieceContinuous (v D) (v R)) :=
  dall (dall (dimp (dmem (.inl (.inr ())) (.inl (.inl D)))
    (dimp (dapp (.inl (.inl R)) (.inl (.inr ())) (.inr ()))
      (dall (dimp (dnat (.inr ()))
        (dex (dand (dnat (.inr ()))
          (dall (dall (dimp
            (dmem (.inl (.inr ())) (.inl (.inl (.inl (.inl (.inl (.inl D)))))))
            (dimp (dagrees (.inl (.inr ())) (.inl (.inl (.inl (.inl (.inl (.inr ()))))))
              (.inl (.inl (.inr ()))))
             (dimp (dapp (.inl (.inl (.inl (.inl (.inl (.inl R)))))) (.inl (.inr ())) (.inr ()))
              (dall (diff
                (dapp (.inl (.inl (.inl (.inl (.inl (.inr ()))))))
                  (.inl (.inl (.inl (.inl (.inr ()))))) (.inr ()))
                (dapp (.inl (.inr ())) (.inl (.inl (.inl (.inl (.inr ()))))) (.inr ()))
              ))))))))))))))

/-- A single internal table suffices for every input of the given piece.
No external code for the piece or the graph is used by the computation. -/
theorem zf_piece (h : M ⊨ zf) {A D R B : M} (hD : cantorSubset D)
    (hg : graph R D B) (hwin : ∀ r w, mem r D → app R r w → winningCode A r w)
    (hcont : pieceContinuous D R) :
    ∃ c, binary c ∧ ∀ r, mem r D → lookupDomain A c r := by
  obtain ⟨c, hc⟩ := Piece.makeTable h D R
  refine ⟨c, hc.1, fun r hr => ?_⟩
  obtain ⟨w, hw, _⟩ := hg.2 r hr
  have hk := hwin r w hr hw
  obtain ⟨j, hj⟩ := zf_interleave h hc.1 (hD r hr)
  exact ⟨j, w, hj, hk, open_lookup h hj hk.binary_code
    (Piece.hit_total h hc hcont hr (hD r hr) hw hk.binary_code)
    (Piece.hit_sound h hc hr hw hk.binary_code)⟩

end IU822Internal
