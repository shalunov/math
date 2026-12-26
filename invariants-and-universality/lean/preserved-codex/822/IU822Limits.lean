import IU822Maximal

/-!
Continuity from below for the internally defined Borel probability.
The differences and their partial sums are internal sequences. All
arguments involving the length of an initial segment use ZF induction.
-/
namespace IU822Internal
open FirstOrder FirstOrder.Language Code DiagProb JoinProof IU822Internal.Maximal
universe u
variable {M : Type u} [L.Structure M]

namespace MeasureLimits

theorem borel_diff (h : M ⊨ zf) {X Y : M} (hx : borel X) (hy : borel Y) :
    ∃ B, borel B ∧ ∀ r, mem r B ↔ mem r X ∧ ¬mem r Y := by
  obtain ⟨Z, hz, hcomp⟩ := zf_borel_complement h hx
  obtain ⟨e, he⟩ := zf_empty h
  obtain ⟨o, ho⟩ := zf_succ h e
  obtain ⟨G, D, hg, hb, hp⟩ := pad_sequence h he ho hz hy
  obtain ⟨W, hw, hwg⟩ := zf_borel_union h hg hb
  have hu := pad_union h he ho hp hwg
  obtain ⟨B, hB, hc⟩ := zf_borel_complement h hw
  refine ⟨B, hB, fun r => (hc r).trans ⟨?_, ?_⟩⟩
  · rintro ⟨hr, hm⟩
    refine ⟨?_, fun hy' => hm ((hu r).mpr (Or.inr hy'))⟩
    by_contra hx'
    exact hm ((hu r).mpr (Or.inl ((hcomp r).mpr ⟨hr, hx'⟩)))
  · rintro ⟨hr, hm⟩
    exact ⟨hx.1 r hr, fun hw' => ((hu r).mp hw').elim (fun hz' =>
      ((hcomp r).mp hz').2 hr) hm⟩

def atTerm (F i r : M) : Prop := ∃ B, app F i B ∧ mem r B

def earlier (F i r : M) : Prop := ∃ j, mem j i ∧ atTerm F j r

def increment (F i X : M) : Prop :=
  ∀ r, mem r X ↔ atTerm F i r ∧ ¬ earlier F i r

def incGraph (F i p : M) : Prop := ∃ X, orderedPair p i X ∧ increment F i X

private theorem datTerm {α : Type} (F i r : α) :
    Expressible (M := M) (fun valuation => atTerm (valuation F) (valuation i) (valuation r)) :=
  (dex (dand (dapp (.inl F) (.inl i) (.inr ())) (dmem (.inl r) (.inr ()))))


private theorem dearlier {α : Type} (F i r : α) :
    Expressible (M := M) (fun valuation => earlier (valuation F) (valuation i) (valuation r)) :=
  (dex (dand (dmem (.inr ()) (.inl i)) (datTerm (.inl F) (.inr ()) (.inl r))))


private theorem dincrement {α : Type} (F i X : α) :
    Expressible (M := M) (fun valuation => increment (valuation F) (valuation i) (valuation X)) :=
  (dall (Code.diff (dmem (.inr ()) (.inl X)) (dand (datTerm (.inl F) (.inl i) (.inr ())) (dnot (dearlier (.inl F) (.inl i) (.inr ()))))))


private theorem dincGraph {α : Type} (F i p : α) :
    Expressible (M := M) (fun valuation => incGraph (valuation F) (valuation i) (valuation p)) :=
  (dex (dand (dorderedPair (.inl p) (.inl i) (.inr ())) (dincrement (.inl F) (.inl i) (.inr ()))))



theorem read {F D i : M} (hf : sequenceIn F D) (hi : nat i) : ∃ X, app F i X := by
  obtain ⟨w, hw, hg⟩ := hf
  obtain ⟨X, hx, _⟩ := hg.2 i ((hw.mem_iff _).mpr hi)
  exact ⟨X, hx⟩

theorem term_iff {F D i X : M} (hf : sequenceIn F D) (hx : app F i X) (r : M) :
    atTerm F i r ↔ mem r X := by
  obtain ⟨_, _, hg⟩ := hf
  refine ⟨?_, fun hm => ⟨X, hx, hm⟩⟩
  rintro ⟨Y, hy, hm⟩
  exact app_unique hg hy hx ▸ hm

private theorem d_asc {α : Type} (F j : α) :
    Expressible (M := M) (fun v => (∀ i, (∀ X, (∀ Y, ((mem i (v j)) → ((app (v F) i X) → ((app (v F) (v j) Y) → (sub X Y)))))))) :=
  (dall (dall (dall (dimp (dmem (.inl (.inl (.inr ()))) (.inl (.inl (.inl j)))) (dimp (dapp (.inl (.inl (.inl F))) (.inl (.inl (.inr ()))) (.inl (.inr ()))) (dimp (dapp (.inl (.inl (.inl F))) (.inl (.inl (.inl j))) (.inr ())) (dsub (.inl (.inr ())) (.inr ()))))))))

private theorem def_asc (F : M) :
    (Set.univ : Set M).Definable₁ L {j | (∀ i, (∀ X, (∀ Y, ((mem i j) → ((app F i X) → ((app F j Y) → (sub X Y)))))))} :=
  parameters (M := M) (n := 1) (k := 1)
    (d_asc (M := M) (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0)) ![F]


theorem ascending (h : M ⊨ zf) {F D : M} (hf : sequenceIn F D)
    (hinc : ∀ i j B C, nat i → succ i j → app F i B → app F j C → sub B C) :
    ∀ j, nat j → ∀ i X Y, mem i j → app F i X → app F j Y → sub X Y := by
  refine zf_induction h (def_asc F) ?_ ?_
  · intro j hj i X Y hi
    exact (hj _ hi).elim
  · intro k j hk ih hkj i X Y hi hx hy
    rcases (hkj i).mp hi with hik | rfl
    · obtain ⟨Z, hz⟩ := read hf hk
      exact fun r hr => hinc _ _ _ _ hk hkj hz hy r (ih _ _ _ hik hx hz r hr)
    · exact hinc _ _ _ _ hk hkj hx hy

theorem earlier_succ (h : M ⊨ zf) {F D i j X : M} (hf : sequenceIn F D)
    (hinc : ∀ i j B C, nat i → succ i j → app F i B → app F j C → sub B C)
    (hi : nat i) (hj : succ i j) (hx : app F i X) (r : M) :
    earlier F j r ↔ mem r X := by
  refine ⟨?_, fun hm => ⟨i, hj.self, X, hx, hm⟩⟩
  rintro ⟨k, hk, hm⟩
  rcases (hj k).mp hk with he | rfl
  · obtain ⟨Y, hy, hr⟩ := hm
    exact ascending h hf hinc _ hi _ _ _ he hy hx r hr
  · exact (term_iff hf hx r).mp hm

theorem increment_zero {F D i X Y : M} (hf : sequenceIn F D) (hi : zero i)
    (hx : app F i X) : increment F i Y ↔ ∀ r, mem r Y ↔ mem r X := by
  have he : ∀ r, (atTerm F i r ∧ ¬earlier F i r) ↔ mem r X := by
    intro r
    refine ⟨fun hm => (term_iff hf hx r).mp hm.1,
      fun hm => ⟨(term_iff hf hx r).mpr hm, ?_⟩⟩
    rintro ⟨j, hj, _⟩
    exact hi j hj
  exact ⟨fun h r => (h r).trans (he r), fun h r => (h r).trans (he r).symm⟩

theorem increment_succ (h : M ⊨ zf) {F D i j X Y Z : M} (hf : sequenceIn F D)
    (hinc : ∀ i j B C, nat i → succ i j → app F i B → app F j C → sub B C)
    (hi : nat i) (hj : succ i j) (hx : app F i X) (hy : app F j Y) :
    increment F j Z ↔ ∀ r, mem r Z ↔ mem r Y ∧ ¬mem r X := by
  have he : ∀ r, (atTerm F j r ∧ ¬earlier F j r) ↔ (mem r Y ∧ ¬mem r X) :=
    fun r => and_congr (term_iff hf hy r) (not_congr (earlier_succ h hf hinc hi hj hx r))
  exact ⟨fun hz r => (hz r).trans (he r), fun hz r => (hz r).trans (he r).symm⟩



theorem increments (h : M ⊨ zf) {F D : M} (hf : sequenceIn F D)
    (hb : ∀ i B, nat i → app F i B → borel B)
    (hinc : ∀ i j B C, nat i → succ i j → app F i B → app F j C → sub B C) :
    ∃ G C, sequenceIn G C ∧ (∀ i B, nat i → app G i B → borel B) ∧
      ∀ i B, nat i → (app G i B ↔ increment F i B) := by
  have hex : ∀ i, nat i → ∃ Y, borel Y ∧ increment F i Y := by
    intro i hi
    obtain ⟨X, hx⟩ := read hf hi
    rcases zf_pred h hi with ho | ⟨k, hk, hki⟩
    · exact ⟨X, hb _ _ hi hx, (increment_zero hf ho hx).mpr (fun _ => Iff.rfl)⟩
    obtain ⟨B, hB⟩ := read hf hk
    obtain ⟨Y, hy, hd⟩ := borel_diff h (hb _ _ hi hx) (hb _ _ hk hB)
    exact ⟨Y, hy, (increment_succ h hf hinc hk hki hB hx).mpr hd⟩
  have uniq : ∀ i X Y, increment F i X → increment F i Y → X = Y :=
    fun _ X Y hx hy => zf_extensionality h X Y (fun r => (hx r).trans (hy r).symm)
  obtain ⟨w, hw⟩ := zf_omega h
  obtain ⟨C, hc, _⟩ := zf_borelFamily h
  have hd : (Set.univ : Set M).Definable₂ L {q | incGraph F q.1 q.2} :=
    parameters (M := M) (n := 1) (k := 2)
      (dincGraph (α := Fin 1 ⊕ Fin 2) (.inl 0) (.inr 0) (.inr 1)) ![F]
  have ht : ∀ i, mem i w → ∃! Y, increment F i Y := by
    intro i hi
    obtain ⟨X, _, hx⟩ := hex i ((hw.mem_iff i).mp hi)
    exact ⟨X, hx, fun Y hy => uniq i Y X hy hx⟩
  have hc' : ∀ i Y, mem i w → increment F i Y → mem Y C := by
    intro i Y hi hy
    obtain ⟨X, hbX, hx⟩ := hex i ((hw.mem_iff i).mp hi)
    exact (hc.2 Y).mpr (uniq _ _ _ hx hy ▸ hbX)
  obtain ⟨G, hg, he⟩ := CodeChoice.replaceGraph h w C (increment F) hd ht hc'
  exact ⟨G, C, ⟨w, hw, hg⟩, fun _ _ _ ha => (hc.2 _).mp (app_typed hg ha).2,
    fun i B hi => he i B ((hw.mem_iff i).mpr hi)⟩

theorem disjoint (h : M ⊨ zf) {F G : M}
    (he : ∀ i B, nat i → (app G i B ↔ increment F i B)) : disjointSequence G := by
  intro i j hi hj hne X Y hx hy r hr hs
  obtain ⟨ha, hna⟩ := (((he i X hi).mp hx) r).mp hr
  obtain ⟨hb, hnb⟩ := (((he j Y hj).mp hy) r).mp hs
  rcases comparable h hi hj with (hij | heq) | hji
  · exact hnb ⟨i, hij, ha⟩
  · exact hne heq
  · exact hna ⟨j, hji, hb⟩

private theorem d_bound {α : Type} (F U i : α) :
    Expressible (M := M) (fun v => (∀ X, ((app (v F) (v i) X) → (sub X (v U))))) :=
  (dall (dimp (dapp (.inl F) (.inl i) (.inr ())) (dsub (.inr ()) (.inl U))))

private theorem def_bound (F U : M) :
    (Set.univ : Set M).Definable₁ L {i | (∀ X, ((app F i X) → (sub X U)))} :=
  parameters (M := M) (n := 2) (k := 1)
    (d_bound (M := M) (α := Fin 2 ⊕ Fin 1) (.inl 0) (.inl 1) (.inr 0)) ![F, U]


theorem union (h : M ⊨ zf) {F D G C U : M} (hf : sequenceIn F D) (hg : sequenceIn G C)
    (hinc : ∀ i j B E, nat i → succ i j → app F i B → app F j E → sub B E)
    (he : ∀ i B, nat i → (app G i B ↔ increment F i B)) (hu : unionOf G U) :
    unionOf F U := by
  have hbound : ∀ i, nat i → ∀ X, app F i X → sub X U := by
    refine zf_induction h (def_bound F U) ?_ ?_
    · intro i hi X hx r hr
      have hn := zero.nat h hi
      have h0 : increment F i X := (increment_zero hf hi hx).mpr (fun _ => Iff.rfl)
      exact (hu r).mpr ⟨i, X, hn, (he i X hn).mpr h0, hr⟩
    · intro i j hi ih hij Y hy r hr
      obtain ⟨X, hx⟩ := read hf hi
      by_cases hm : mem r X
      · exact ih X hx r hm
      have hj := nat.succ h hi hij
      obtain ⟨Z, hz⟩ := read hg hj
      have hd := (increment_succ h hf hinc hi hij hx hy).mp ((he j Z hj).mp hz)
      exact (hu r).mpr ⟨j, Z, hj, hz, (hd r).mpr ⟨hr, hm⟩⟩
  intro r
  constructor
  · intro hr
    obtain ⟨i, X, hi, hx, hX⟩ := (hu r).mp hr
    obtain ⟨B, hb, hm⟩ := ((((he i X hi).mp hx) r).mp hX).1
    exact ⟨i, B, hi, hb, hm⟩
  · rintro ⟨i, X, hi, hx, hr⟩
    exact hbound i hi X hx r hr



theorem sum_unique (h : M ⊨ zf) {x y p q : M} (hp : unitCut p) (hq : unitCut q)
    (hsp : sumCut x y p) (hsq : sumCut x y q) : p = q := by
  have le : sub p q := cut_sub h hp (fun a b ha =>
    (hsq a b (app_fraction hp ha).1).mpr ((hsp a b (app_fraction hp ha).1).mp ha))
  have ge : sub q p := cut_sub h hq (fun a b ha =>
    (hsp a b (app_fraction hq ha).1).mpr ((hsq a b (app_fraction hq ha).1).mp ha))
  exact zf_extensionality h p q (fun r => ⟨le r, ge r⟩)

private theorem d_psum {α : Type} (F S μ i : α) :
    Expressible (M := M) (fun v => (∀ X, (∀ j, (∀ q, ((app (v F) (v i) X) → ((succ (v i) j) → ((app (v S) j q) → (app (v μ) X q)))))))) :=
  (dall (dall (dall (dimp (dapp (.inl (.inl (.inl F))) (.inl (.inl (.inl i))) (.inl (.inl (.inr ())))) (dimp (dsucc (.inl (.inl (.inl i))) (.inl (.inr ()))) (dimp (dapp (.inl (.inl (.inl S))) (.inl (.inr ())) (.inr ())) (dapp (.inl (.inl (.inl μ))) (.inl (.inl (.inr ()))) (.inr ()))))))))

private theorem def_psum (F S μ : M) :
    (Set.univ : Set M).Definable₁ L {i | (∀ X, (∀ j, (∀ q, ((app F i X) → ((succ i j) → ((app S j q) → (app μ X q)))))))} :=
  parameters (M := M) (n := 3) (k := 1)
    (d_psum (M := M) (α := Fin 3 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inr 0)) ![F, S, μ]


/-- The partial sum after processing index i is the value on F(i). -/
theorem partial_value (h : M ⊨ zf) {μ F D G S : M} (hm : borelProbability μ)
    (hf : sequenceIn F D)
    (hinc : ∀ i j B E, nat i → succ i j → app F i B → app F j E → sub B E)
    (he : ∀ i B, nat i → (app G i B ↔ increment F i B)) (hs : partialSums μ G S) :
    ∀ i, nat i → ∀ X j q, app F i X → succ i j → app S j q → app μ X q := by
  obtain ⟨_, _, _, sg⟩ := hs.1
  refine zf_induction h (def_psum F S μ) ?_ ?_
  · intro i hi X j q hx hj hq
    have hn := zero.nat h hi
    obtain ⟨Z, z, p, q', hz, hv, hp, hq', hsum⟩ := hs.2.2.2 i j hn hj
    have eq := app_unique sg hq' hq
    subst q'
    have eqZ := zf_extensionality h Z X ((increment_zero hf hi hx).mp ((he i Z hn).mp hz))
    subst Z
    obtain ⟨e, he0, hse⟩ := hs.2.2.1
    have eqe := zf_zero_unique h he0 hi
    subst e
    have eqp := app_unique sg hp hse
    subst p
    have eqz := sum_zero h (cut_of_value hm hv) hi
      (hs.2.1 j q (nat.succ h hn hj) hq) (Or.inr hsum)
    exact eqz.symm ▸ hv
  · intro k i hk ih hki X j q hx hj hq
    have hi := nat.succ h hk hki
    obtain ⟨B, hb⟩ := read hf hk
    obtain ⟨Z, z, p, q', hz, hv, hp, hq', hsum⟩ := hs.2.2.2 i j hi hj
    have eq := app_unique sg hq' hq
    subst q'
    have hd := (increment_succ h hf hinc hk hki hb hx).mp ((he i Z hi).mp hz)
    have hvb := ih B i p hb hki hp
    obtain ⟨W, w, _, hu, hw, hsw⟩ := two_term h hm hvb hv
      (fun r hB hZ => ((hd r).mp hZ).2 hB)
    have eqW : W = X := by
      refine zf_extensionality h W X (fun r => (hu r).trans ⟨?_, ?_⟩)
      · rintro (hB | hZ)
        · exact hinc _ _ _ _ hk hki hb hx r hB
        · exact ((hd r).mp hZ).1
      · intro hX
        by_cases hB : mem r B
        · exact Or.inl hB
        · exact Or.inr ((hd r).mpr ⟨hX, hB⟩)
    have eqw := sum_unique h (cut_of_value hm hw) (hs.2.1 j q (nat.succ h hi hj) hq) hsw hsum
    subst W w
    exact hw


end MeasureLimits

/-- Continuity from below for any internal Borel probability. The same
element p of the union's measure cut is present at a finite internal stage. -/
theorem borelProbability.continuous_below (h : M ⊨ zf) {μ F D U v p : M}
    (hm : borelProbability μ) (hf : sequenceIn F D)
    (hb : ∀ i B, nat i → app F i B → borel B)
    (hinc : ∀ i j B C, nat i → succ i j → app F i B → app F j C → sub B C)
    (hu : ∀ r, mem r U ↔ ∃ i B, nat i ∧ app F i B ∧ mem r B)
    (hv : app μ U v) (hp : mem p v) :
    ∃ i B w, nat i ∧ app F i B ∧ app μ B w ∧ mem p w := by
  obtain ⟨G, C, hg, hbg, he⟩ := MeasureLimits.increments h hf hb hinc
  obtain ⟨V, y, S, _, hu', hy, hc, hs, hsup⟩ :=
    hm.series hg hbg (MeasureLimits.disjoint h he)
  have huF := MeasureLimits.union h hf hg hinc he hu'
  have eqV := zf_extensionality h V U (fun r => (huF r).trans (hu r).symm)
  subst V
  have eqy := measure_unique hm hy hv
  subst y
  obtain ⟨a, b, hab, hfr, _⟩ := hc.1 p hp
  obtain ⟨j, w, hj, hw, q, hq, hqw⟩ := (hsup a b hfr).mp ⟨p, hab, hp⟩
  have hpw : mem p w := zf_orderedPair_unique h hq hab ▸ hqw
  rcases zf_pred h hj with hz | ⟨i, hi, hij⟩
  · obtain ⟨e, he0, hse⟩ := hs.2.2.1
    have eqe := zf_zero_unique h he0 hz
    subst e
    obtain ⟨_, _, _, sg⟩ := hs.1
    have eqw := app_unique sg hw hse
    exact (hz p (eqw ▸ hpw)).elim
  · obtain ⟨B, hB⟩ := MeasureLimits.read hf hi
    have hval := MeasureLimits.partial_value h hm hf hinc he hs i hi B j w hB hij hw
    exact ⟨i, B, w, hi, hB, hval, hpw⟩

end IU822Internal
