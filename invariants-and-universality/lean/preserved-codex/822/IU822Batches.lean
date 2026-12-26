import IU822Clopens
import IU822Limits
import IU822Envelopes

/-! Finite clopen moves for the measure game. All searches and inductions
below are over the natural numbers of the given structure. -/
namespace IU822Internal
open FirstOrder FirstOrder.Language Code DiagProb StrategyCoding MeasureLimits
  IU822Internal.Maximal ClopenBans
universe u
variable {M : Type u} [L.Structure M]

namespace Batches

theorem adjacent (h : M ⊨ zf) {v e : M} (hv : unitCut v) (he : nat e) (he' : ¬zero e) :
    ∃ a j, nat a ∧ succ a j ∧ (zero a ∨ app v a e) ∧ ¬app v j e := by
  by_contra hbad
  have hd : (Set.univ : Set M).Definable₁ L {a | zero a ∨ app v a e} :=
    parameters (M := M) (n := 2) (k := 1)
      (dor (dzero (α := Fin 2 ⊕ Fin 1) (.inr 0))
        (dapp (α := Fin 2 ⊕ Fin 1) (.inl 0) (.inr 0) (.inl 1))) ![v,e]
  have hall : zero e ∨ app v e e := by
    refine zf_induction h hd (fun _ hz => .inl hz) ?_ e he
    intro i j hi ih hij
    exact .inr (Classical.byContradiction fun hn => hbad ⟨i, j, hi, hij, ih, hn⟩)
  exact zf_no_mem_self h e (app_fraction hv (hall.resolve_left he')).2

theorem find_level (h : M ⊨ zf) {μ U v a e : M} (hm : borelProbability μ)
    (hu : openCantor U) (hv : app μ U v) (hl : zero a ∨ app v a e) :
    ∃ q B, nat q ∧ banCode q B ∧ sub B U ∧ borel B ∧
      (zero a ∨ ∃ w, app μ B w ∧ app w a e) := by
  rcases hl with ha | ⟨p, hp, hpm⟩
  · obtain ⟨q, hq, hb⟩ := zf_emptyBan h ha
    exact ⟨q, a, hq, hb, fun x hx => (ha x hx).elim, zf_borel_empty h ha, .inl ha⟩
  obtain ⟨F, D, hf, hb, hinc, hun, hban⟩ := hu.exhaust h
  obtain ⟨i, B, w, hi, hiB, hw, hw'⟩ := hm.continuous_below h hf hb hinc hun hv hpm
  obtain ⟨hs, q, hq, hqB⟩ := hban i B hi hiB
  exact ⟨q, B, hq, hqB, hs, hb i B hi hiB, .inr ⟨w, hw, p, hp, hw'⟩⟩

end Batches

theorem borelProbability.batch (h : M ⊨ zf) {μ U v b : M} (hm : borelProbability μ)
    (hu : openCantor U) (hv : app μ U v) (hb : unitCut b) (hp : ¬zero b) :
    ∃ q B Y y, nat q ∧ banCode q B ∧ sub B U ∧
      (∀ r, mem r Y ↔ mem r U ∧ ¬mem r B) ∧ app μ Y y ∧ sub y b := by
  obtain ⟨o, ho⟩ := zf_empty h
  obtain ⟨i, hi⟩ := zf_succ h o
  obtain ⟨t, ht⟩ := zf_succ h i
  obtain ⟨f, hf⟩ := zf_succ h t
  have hn := ((zero.nat h ho |>.succ h hi).succ h ht).succ h hf
  obtain ⟨e, hfe, hbe⟩ := positive_scale h hb hp hn
  obtain ⟨a, j, ha, haj, hl, hsmall⟩ :=
    Batches.adjacent h (cut_of_value hm hv) hfe.2.1 hfe.2.2
  obtain ⟨q, B, hq, hban, hsub, hB, hlevel⟩ := Batches.find_level h hm hu hv hl
  obtain ⟨Y, hY, hdiff⟩ := borel_diff h (borel_of_value hm hv) hB
  obtain ⟨y, hy, _⟩ := hm.value hY
  exact ⟨q, B, Y, y, hq, hban, hsub, hdiff, hy,
    scale_bound h hm hb ho hi ht hf hfe hbe ha hv haj hsmall hB hsub hy hdiff hlevel⟩

theorem DiagProb.openCantor.diff (h : M ⊨ zf) {U C V : M}
    (hu : openCantor U) (hc : closedCantor C)
    (hV : ∀ x, mem x V ↔ mem x U ∧ ¬mem x C) : openCantor V := by
  refine ⟨fun x hx => hu.1 x ((hV x).mp hx).1, fun x hx => ?_⟩
  obtain ⟨hxu, hxc⟩ := (hV x).mp hx
  obtain ⟨i, hi, hleft⟩ := hu.2 x hxu
  obtain ⟨j, hj, hright⟩ := hc.2 x (hu.1 x hxu) hxc
  obtain ⟨k, hk, hik, hjk⟩ := DenseChoice.above h hi hj
  exact ⟨k, hk, fun r hr ha => (hV r).mpr
    ⟨hleft r hr (agrees_shorten ha (hk.transitive h i · hik)),
      hright r hr (agrees_shorten ha (hk.transitive h j · hjk))⟩⟩

namespace Batches

/-- A common prefix length suffices for every listed cylinder. -/
def lengths (t i : M) : Prop :=
  ∃ m, nat m ∧ ∀ j k p n, mem j i → app t j k → enc p k → history p n → mem n m

theorem dlengths {α : Type} (t i : α) :
    Expressible (M := M) (fun v => lengths (v t) (v i)) :=
  dex (dand (dnat (.inr ())) (dall (dall (dall (dall
    (dimp (dmem (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inl (.inl (.inl i))))))
    (dimp (dapp (.inl (.inl (.inl (.inl (.inl t))))) (.inl (.inl (.inl (.inr ()))))
        (.inl (.inl (.inr ()))))
    (dimp (denc (.inl (.inr ())) (.inl (.inl (.inr ()))))
    (dimp (dhistory (.inl (.inr ())) (.inr ()))
      (dmem (.inr ()) (.inl (.inl (.inl (.inl (.inr ())))))))))))))))

theorem length_bound (h : M ⊨ zf) {t l : M} (ht : history t l) : lengths t l := by
  obtain ⟨w, hw, hl, gt⟩ := ht
  have hd : (Set.univ : Set M).Definable₁ L {i | lengths t i} :=
    parameters (M := M) (n := 1) (k := 1)
      (dlengths (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0)) ![t]
  refine zf_induction h hd ?_ ?_ l ((hw.mem_iff l).mp hl)
  · exact fun e he => ⟨e, he.nat h, fun j _ _ _ hj => (he j hj).elim⟩
  · rintro i i' _ ⟨m, hm, hall⟩ hii'
    by_cases hex : ∃ k p n, app t i k ∧ enc p k ∧ history p n
    · obtain ⟨k, p, n, ha, hp, hn⟩ := hex
      have hnn : nat n := by
        obtain ⟨a, ha', hn', _⟩ := hn
        exact ⟨a, ha', hn'⟩
      obtain ⟨d, hd', hmd, hnd⟩ := DenseChoice.above h hm hnn
      refine ⟨d, hd', fun j a q b hj ht' hq hb => ?_⟩
      rcases (hii' j).mp hj with hji | rfl
      · exact hd'.transitive h m b hmd (hall j a q b hji ht' hq hb)
      · have ek := app_unique gt ht' ha
        subst a
        have ep := hq.inj h hp
        subst q
        exact history_length h hn hb ▸ hnd
    · refine ⟨m, hm, fun j a q b hj ht' hq hb => ?_⟩
      rcases (hii' j).mp hj with hji | rfl
      · exact hall j a q b hji ht' hq hb
      · exact (hex ⟨a, q, b, ht', hq, hb⟩).elim

def constantOn (B n : M) : Prop :=
  ∀ x y, mem x B → binary y → agrees y x n → mem y B

theorem modulus (h : M ⊨ zf) {q B : M} (hb : banCode q B) :
    ∃ n, nat n ∧ constantOn B n := by
  obtain ⟨t, l, ht⟩ := list_of_code h hb
  obtain ⟨m, hm, hall⟩ := length_bound h ht.1
  refine ⟨m, hm, fun x y hx hy ha => ?_⟩
  obtain ⟨_, j, k, hj, hk, p, n, hp, hxp⟩ := (ht.2 x).mp hx
  have hnm := hall j k p n hj hk hp hxp.1
  exact (ht.2 y).mpr ⟨hy, j, k, hj, hk, p, n, hp, hxp.1, agrees_trans hxp.2
    (agrees_symm (agrees_shorten ha (hm.transitive h n · hnm)))⟩

/-- Every length-n cylinder admits a finite bound for the codes needed
to cover its points in U. -/
def localCover (U n : M) : Prop :=
  ∀ r, binary r → ∃ i, nat i ∧ ∀ x, mem x U → agrees x r n →
    ∃ k, mem k i ∧ inside U k x

theorem dlocalCover {α : Type} (U n : α) :
    Expressible (M := M) (fun v => localCover (v U) (v n)) :=
  dall (dimp (dbinary (.inr ())) (dex (dand (dnat (.inr ()))
    (dall (dimp (dmem (.inr ()) (.inl (.inl (.inl U))))
      (dimp (dagrees (.inr ()) (.inl (.inl (.inr ()))) (.inl (.inl (.inl n))))
        (dex (dand (dmem (.inr ()) (.inl (.inl (.inr ()))))
          (dinside (.inl (.inl (.inl (.inl U)))) (.inr ()) (.inl (.inr ())))))))))))

theorem at_modulus (h : M ⊨ zf) {U n : M} (hn : nat n) (hc : constantOn U n) :
    localCover U n := by
  intro r hr
  obtain ⟨p, hp, _⟩ := zf_playPrefix h (hr.baire h) hn
  obtain ⟨k, hk, _⟩ := enc_total h hp.1
  obtain ⟨i, hi⟩ := zf_succ h k
  refine ⟨i, hk.nat.succ h hi, fun x hx ha => ⟨k, hi.self, p, n, hk,
    ⟨hp.1, agrees_trans hp.2 (agrees_symm ha)⟩, fun y hy hpy => ?_⟩⟩
  exact hc x y hx hy (agrees_trans (agrees_trans (agrees_symm hpy.2) hp.2) (agrees_symm ha))

theorem merge_branches (h : M ⊨ zf) {U n m : M} (hu : cantorSubset U)
    (hn : nat n) (hs : succ n m) (hm : localCover U m) : localCover U n := by
  intro r _
  have branch (b : M) : ∃ i, nat i ∧ ∀ x, mem x U → agrees x r n → app x n b →
      ∃ k, mem k i ∧ inside U k x := by
    by_cases hex : ∃ y, mem y U ∧ agrees y r n ∧ app y n b
    · obtain ⟨y, hy, hyr, hyb⟩ := hex
      obtain ⟨i, hi, hall⟩ := hm y (hu y hy)
      refine ⟨i, hi, fun x hx hxr hxb => hall x hx ?_⟩
      intro j hj a
      rcases (hs j).mp hj with hjn | rfl
      · exact (hxr j hjn a).trans (hyr j hjn a).symm
      · exact CodeChoice.eq_move ((hu x hx).baire h) ((hu y hy).baire h) hxb hyb a
    · exact ⟨n, hn, fun x hx hxr hxb => (hex ⟨x, hx, hxr, hxb⟩).elim⟩
  obtain ⟨o, ho⟩ := zf_empty h
  obtain ⟨s, hs'⟩ := zf_succ h o
  obtain ⟨i, hi, hi'⟩ := branch o
  obtain ⟨j, hj, hj'⟩ := branch s
  obtain ⟨l, hl, hil, hjl⟩ := DenseChoice.above h hi hj
  refine ⟨l, hl, fun x hx ha => ?_⟩
  obtain ⟨w, t, hw, ht, gx⟩ := hu x hx
  obtain ⟨b, hb, _⟩ := gx.2 n ((hw.mem_iff n).mpr hn)
  rcases (ht b).mp (app_typed gx hb).2 with hbo | ⟨o', ho', hb'⟩
  · have e := zf_zero_unique h hbo ho
    subst b
    obtain ⟨k, hk, hk'⟩ := hi' x hx ha hb
    exact ⟨k, hl.transitive h i k hil hk, hk'⟩
  · have eo := zf_zero_unique h ho' ho
    subst o'
    have es := zf_succ_unique h hb' hs'
    subst b
    obtain ⟨k, hk, hk'⟩ := hj' x hx ha hb
    exact ⟨k, hl.transitive h j k hjl hk, hk'⟩

theorem code_of_modulus (h : M ⊨ zf) {U n : M} (hu : cantorSubset U)
    (hn : nat n) (hc : constantOn U n) : borel U ∧ ∃ q, nat q ∧ banCode q U := by
  obtain ⟨e, he⟩ := zf_empty h
  have hzero : localCover U e := by
    by_contra hbad
    have hd : (Set.univ : Set M).Definable₁ L {i | ¬ localCover U i} :=
      parameters (M := M) (n := 1) (k := 1)
        (dnot (dlocalCover (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0))) ![U]
    have hfail : ¬localCover U n := by
      refine zf_induction h hd ?_ ?_ n hn
      · intro o ho
        have eq := zf_zero_unique h ho he
        subst o
        exact hbad
      · exact fun _ _ hi ih hij hj => ih (merge_branches h hu hi hij hj)
    exact hfail (at_modulus h hn hc)
  obtain ⟨r, hr, _⟩ := zf_zeroBinary h he
  obtain ⟨i, hi, hall⟩ := hzero r hr
  obtain ⟨B, _, hb, _⟩ := stage_exists h U i hi
  have eq := zf_extensionality h B U fun x => Iff.intro (hb.subset x)
    (fun hx => (hb x).mpr ⟨hu x hx, hall x hx (fun j hj => (he j hj).elim)⟩)
  exact eq ▸ stage_coded h hi hb

end Batches

theorem banCode.diff_of (h : M ⊨ zf) {p q B C V : M}
    (hb : banCode p B) (hc : banCode q C)
    (hV : ∀ x, mem x V ↔ mem x B ∧ ¬mem x C) :
    borel V ∧ ∃ k, nat k ∧ banCode k V := by
  obtain ⟨i, hi, hi'⟩ := Batches.modulus h hb
  obtain ⟨j, hj, hj'⟩ := Batches.modulus h hc
  obtain ⟨n, hn, hin, hjn⟩ := DenseChoice.above h hi hj
  refine Batches.code_of_modulus h (fun x hx => hb.1.1 x ((hV x).mp hx).1)
    hn (fun x y hx hy ha => ?_)
  obtain ⟨hxb, hxc⟩ := (hV x).mp hx
  exact (hV y).mpr ⟨hi' x y hxb hy (agrees_shorten ha (hn.transitive h i · hin)),
    fun hyc => hxc (hj' y x hyc (hb.1.1 x hxb)
      (agrees_shorten (agrees_symm ha) (hn.transitive h j · hjn)))⟩

theorem banCode.diff (h : M ⊨ zf) {p q B C : M} (hb : banCode p B) (hc : banCode q C) :
    ∃ k V, nat k ∧ borel V ∧ banCode k V ∧
      ∀ x, mem x V ↔ mem x B ∧ ¬mem x C := by
  obtain ⟨V, hV, hd⟩ := borel_diff h (hb.1.borel h) (hc.1.borel h)
  obtain ⟨k, hk, hban⟩ := (hb.diff_of h hc hd).2
  exact ⟨k, V, hk, hV, hban, hd⟩

end IU822Internal
