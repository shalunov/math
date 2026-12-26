import IU822Records
import IU822Merge
import IU822RealChoice
import IU822RealizePayoffs

/-!
One internal lookup oracle for the countably many pieces of the diagonal
lemma. The code for the piece at index n occupies the column ⟨n,i⟩. Neither
the index nor the choice function has to be computed from the input real.
-/
namespace IU822Internal
open FirstOrder FirstOrder.Language Code Oracle DiagProb
universe u
variable {M : Type u} [L.Structure M]

namespace Bank

def readColumn (S p b : M) : Prop :=
  ∃ n i a, pairCode n i p ∧ app S n a ∧ app a i b

theorem dreadColumn {α : Type} (S p b : α) :
    Expressible (M := M) (fun v => readColumn (v S) (v p) (v b)) :=
  dex (dex (dex (dand
    (dpairCode (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inl (.inl (.inl p))))
    (dand (dapp (.inl (.inl (.inl S))) (.inl (.inl (.inr ()))) (.inr ()))
      (dapp (.inr ()) (.inl (.inr ())) (.inl (.inl (.inl b))))))))

theorem dcolumnGraph {α : Type} (S p q : α) :
    Expressible (M := M) (fun v => ∃ b, orderedPair (v q) (v p) b ∧ readColumn (v S) (v p) b) :=
  dex (dand (dorderedPair (.inl q) (.inl p) (.inr ()))
    (dreadColumn (.inl S) (.inl p) (.inr ())))

theorem read_iff (h : M ⊨ zf) {S W D n a i p : M} (hs : graph S W D)
    (ha : app S n a) (hi : pairCode n i p) (b : M) :
    readColumn S p b ↔ app a i b := by
  refine ⟨?_, fun hb => ⟨n, i, a, hi, ha, hb⟩⟩
  rintro ⟨m, j, c, hp, hc, hj⟩
  obtain ⟨rfl, rfl⟩ := hi.inj h hp
  have he := app_unique hs ha hc
  subst c
  exact hj

theorem zf_columns (h : M ⊨ zf) {S D : M} (hs : sequenceIn S D)
    (hb : ∀ n a, nat n → app S n a → binary a) :
    ∃ c, binary c ∧ ∀ n a, nat n → app S n a → column c n a := by
  obtain ⟨W, hw, hg⟩ := hs
  obtain ⟨T, ht⟩ := zf_isTwo h
  have hd : (Set.univ : Set M).Definable₂ L
      {q | ∃ b, orderedPair q.2 q.1 b ∧ readColumn S q.1 b} :=
    parameters (M := M) (n := 1) (k := 2)
      (dcolumnGraph (α := Fin 1 ⊕ Fin 2) (.inl 0) (.inr 0) (.inr 1)) ![S]
  have hf : ∀ p, mem p W → ∃! b, readColumn S p b := by
    intro p hp
    obtain ⟨n, i, hi⟩ := pairCode_surj h ((hw.mem_iff _).mp hp)
    obtain ⟨a, ha, _⟩ := hg.2 n ((hw.mem_iff n).mpr hi.1)
    obtain ⟨_, _, hu, _, ga⟩ := hb n a hi.1 ha
    exact (existsUnique_congr (read_iff h hg ha hi)).mpr (ga.2 i ((hu.mem_iff _).mpr hi.2.1))
  have hc : ∀ p b, mem p W → readColumn S p b → mem b T := by
    rintro _ b _ ⟨n, i, a, hi, ha, hbit⟩
    obtain ⟨_, _, _, hv, ga⟩ := hb n a hi.1 ha
    exact (ht _).mpr ((hv _).mp (app_typed ga hbit).2)
  obtain ⟨c, gc, ec⟩ := CodeChoice.replaceGraph h W T (readColumn S) hd hf hc
  have hbc : binary c := ⟨W, T, hw, ht, gc⟩
  refine ⟨c, hbc, fun n a hn ha => ⟨hbc, hn, hb n a hn ha, ?_⟩⟩
  intro i p hi b
  exact (ec p b ((hw.mem_iff _).mpr hi.2.2.1)).trans (read_iff h hg ha hi b)

end Bank

theorem lookupDomain.mono (h : M ⊨ zf) {A a c r : M}
    (ha : lookupDomain A a r) (hle : turingLe a c) : lookupDomain A c r := by
  obtain ⟨j, w, hj, hw, hred⟩ := ha
  obtain ⟨k, hk⟩ := zf_interleave h hle.2.1 hw.1
  exact ⟨k, w, hk, hw, hred.trans (hj.le h (hle.trans (hk.left h)) (hk.right h))⟩



/-- One code for a whole internal sequence of domains with indexed codes.
    The union is an actual internal set. No test for which piece contains
    the input is requested or needed. -/
theorem zf_lookup_union (h : M ⊨ zf) {A S D F Y : M} (hs : sequenceIn S D)
    (hb : ∀ n a, nat n → app S n a → binary a) (hf : sequenceIn F Y)
    (hl : ∀ n a X, nat n → app S n a → app F n X → ∀ r, mem r X → lookupDomain A a r) :
    ∃ c U, binary c ∧ unionOf F U ∧
      (∀ n a, nat n → app S n a → column c n a) ∧
      ∀ r, mem r U → lookupDomain A c r := by
  obtain ⟨c, hc, cols⟩ := Bank.zf_columns h hs hb
  obtain ⟨w, hw, hg⟩ := hs
  obtain ⟨w', hw', hF⟩ := hf
  have hsuc : ∀ r, inUnion F r → lookupDomain A c r := by
    rintro r ⟨n, X, _, hx, hr⟩
    have hn := (hw'.mem_iff n).mp (app_typed hF hx).1
    obtain ⟨a, ha, _⟩ := hg.2 n ((hw.mem_iff _).mpr hn)
    exact (hl n a X hn ha hx r hr).mono h ((cols n a hn ha).turingLe h)
  obtain ⟨B, hB⟩ := zf_binaryCarrier h
  have hd : (Set.univ : Set M).Definable₁ L {r | inUnion F r} :=
    parameters (M := M) (n := 1) (k := 1)
      (dinUnion (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0)) ![F]
  obtain ⟨U, hU⟩ := zf_separation h B hd
  have hun : unionOf F U := by
    intro r
    refine (hU r).trans ⟨And.right, fun hr => ⟨?_, hr⟩⟩
    obtain ⟨_, _, _, hwc, _⟩ := hsuc r hr
    exact (hB r).mpr hwc.1
  exact ⟨c, U, hc, hun, cols, fun r hr => hsuc r ((hun r).mp hr)⟩



namespace Bank

/-- A potential oracle for the indicated piece. Only codes computing
    winning records for the fixed relation A are selected here. -/
def onPiece (A F n a : M) : Prop :=
  binary a ∧ ∃ X, app F n X ∧ ∀ r, mem r X → lookupDomain A a r

def candidate (A F p : M) : Prop :=
  ∃ n a, orderedPair p n a ∧ nat n ∧ onPiece A F n a

theorem donPiece {α : Type} (A F n a : α) :
    Expressible (M := M) (fun v => onPiece (v A) (v F) (v n) (v a)) :=
  dand (dbinary a) (dex (dand (dapp (.inl F) (.inl n) (.inr ()))
    (dall (dimp (dmem (.inr ()) (.inl (.inr ())))
      (dlookupDomain (.inl (.inl A)) (.inl (.inl a)) (.inr ()))))))

theorem dcandidate {α : Type} (A F p : α) :
    Expressible (M := M) (fun v => candidate (v A) (v F) (v p)) :=
  dex (dex (dand (dorderedPair (.inl (.inl p)) (.inl (.inr ())) (.inr ()))
    (dand (dnat (.inl (.inr ())))
      (donPiece (.inl (.inl A)) (.inl (.inl F)) (.inl (.inr ())) (.inr ())))))

theorem zf_candidates (h : M ⊨ zf) (A F : M) :
    ∃ R, ∀ n a, app R n a ↔ nat n ∧ onPiece A F n a := by
  obtain ⟨W, hw⟩ := zf_omega h
  obtain ⟨B, hb⟩ := zf_binaryCarrier h
  obtain ⟨C, hc⟩ := zf_productBound h W B
  have hd : (Set.univ : Set M).Definable₁ L {p | candidate A F p} :=
    parameters (M := M) (n := 2) (k := 1)
      (dcandidate (α := Fin 2 ⊕ Fin 1) (.inl 0) (.inl 1) (.inr 0)) ![A, F]
  obtain ⟨R, hR⟩ := zf_separation h C hd
  refine ⟨R, fun n a => ⟨?_, ?_⟩⟩
  · rintro ⟨p, hp, hm⟩
    obtain ⟨_, i, b, hip, hi, ha⟩ := (hR p).mp hm
    obtain ⟨rfl, rfl⟩ := orderedPair_inj hp hip
    exact ⟨hi, ha⟩
  · rintro ⟨hn, ha⟩
    obtain ⟨p, hp⟩ := zf_orderedPair h n a
    have hpc := hc p n a ((hw.mem_iff _).mpr hn) ((hb _).mpr ha.1) hp
    exact ⟨p, hp, (hR _).mpr ⟨hpc, n, a, hp, hn, ha⟩⟩

end Bank

/-- The choice of the individual codes can also be performed in the
    model using the opening-move game for countable real-code choice. -/
theorem ad_lookup_union (h : M ⊨ zf) (had : internalAD M) {A F Y : M}
    (hf : sequenceIn F Y)
    (hl : ∀ n X, nat n → app F n X → ∃ a, binary a ∧
      ∀ r, mem r X → lookupDomain A a r) :
    ∃ c U, binary c ∧ unionOf F U ∧ ∀ r, mem r U → lookupDomain A c r := by
  obtain ⟨w, hw, hg⟩ := id hf
  obtain ⟨R, hR⟩ := Bank.zf_candidates h A F
  have ht : ∀ n, nat n → ∃ a, binary a ∧ app R n a := by
    intro n hn
    obtain ⟨X, hx, _⟩ := hg.2 n ((hw.mem_iff _).mpr hn)
    obtain ⟨a, ha, hm⟩ := hl n X hn hx
    exact ⟨a, ha, (hR n a).mpr ⟨hn, ha, X, hx, hm⟩⟩
  obtain ⟨S, W, B, hW, hB, hS, hvalid⟩ := ad_realChoice h had ht
  have hb : ∀ n a, nat n → app S n a → binary a :=
    fun _ _ _ ha => (hB _).mp (app_typed hS ha).2
  have hpiece : ∀ n a X, nat n → app S n a → app F n X →
      ∀ r, mem r X → lookupDomain A a r := by
    intro n a X _ ha hx
    obtain ⟨Z, hz, hr⟩ := ((hR n a).mp (hvalid n a ha)).2.2
    have e := app_unique hg hz hx
    subst Z
    exact hr
  obtain ⟨c, U, hc, hu, _, hlook⟩ :=
    zf_lookup_union h (D := B) ⟨W, hW, hS⟩ hb hf hpiece
  exact ⟨c, U, hc, hu, hlook⟩


end IU822Internal
