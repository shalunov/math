import IU891Evaluation

/-! A prefix comparison and deletion principle. All intervening factors
are eliminated by their actual ultrafilter laws in the original order. -/
open IU16410 IU823FO IU881 Classical
open IU882 (Ultra Big big_congr)
noncomputable section
namespace IU891.Ordered
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {n i j k : N M}
variable {p x y B C E : M.obj}
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

variable {w : Table M}

theorem valid_le (v : Valid w n) (h : k ≤ n) : Valid w k :=
  fun a l => v a (tll l h)

theorem compare_at (v : Valid w n) (l : k ≤ n)
    (e : ∀ p, At w k p → (Holds w n B k p ↔ M.mem p C)) (h : i ≤ k) (a : At w i p) :
    Holds w n B i p ↔ Holds w k C i p := by
  suffices t : ∀ q, At w i q → (Holds w n B i q ↔ Holds w k C i q) from t _ a
  apply backwards (r:=fun j => ∀ q, At w j q → (Holds w n B j q ↔ Holds w k C j q))
    _ _ _ h
  · intro Γ A j u
    apply D.all
    apply D.imp (atD _ u.up (V.last _))
    exact (holdsD _ (Num.const _) (V.const _) u.up (V.last _)).iff
      (holdsD _ (Num.const _) (V.const _) u.up (V.last _))
  · intro q hq
    rw [finish]
    exact e _ hq
  intro j hj ih q hq
  rw [step w v (tll hj l) hq,step w (valid_le v l) hj hq]
  exact big_congr (v j (tll hj l)).2 (fun _ hx => ih _
    (extend w hq (v j (tll hj l)).1 hx))

/-- If a predicate ignores positions i through k-1, evaluation across
those positions leaves its truth unchanged, including for empty intervals. -/
theorem skip (v : Valid w n) (l : k ≤ n) {R : M.obj → Prop} (d : D (base M) R)
    (endAt : ∀ q, At w k q → (Holds w n B k q ↔ R q))
    (fixed : ∀ j, i ≤ j → j < k → ∀ q, At w j q →
      ∀ z, M.mem z (space w j) → (R (snoc j q z) ↔ R q))
    (h : i ≤ k) (a : At w i p) : Holds w n B i p ↔ R p := by
  suffices t : i ≤ i → ∀ q, At w i q → (Holds w n B i q ↔ R q) from t (refl _) _ a
  apply backwards (r:=fun j => i ≤ j → ∀ q, At w j q → (Holds w n B j q ↔ R q)) _ _ _ h
  · intro Γ A j u
    apply D.imp ((Num.const _).le u)
    apply D.all
    apply D.imp (atD _ u.up (V.last _))
    apply D.iff (holdsD _ (Num.const _) (V.const _) u.up (V.last _))
    apply D.pull (B:=A.up) (r:=Prod.snd) d
    intro f hf
    rcases hf with rfl|⟨c,rfl⟩
    · exact .inl rfl
    · exact A.up.param c
  · exact fun _ => endAt
  intro j hj ih b q hq
  have hn := tll hj l
  obtain ⟨sub,u⟩ := v j hn
  rw [step w v hn hq]
  exact (big_congr (q:=fun _ => R q) u (fun z hz =>
    (ih (ll b (le_of_lt (next j))) _ (extend w hq sub hz)).trans
      (fixed _ b hj q hq z hz))).trans (big_const u)

theorem prefix_read (v : Valid w n) (h : k ≤ n)
    (e : ∀ q, At w n q → (M.mem q B ↔ M.mem (trunc k q) C)) (l : i ≤ k) (a : At w i p) :
    Holds w n B i p ↔ Holds w k C i p := by
  apply compare_at v h _ l a
  intro r hr
  have q := skip (B:=B) v (refl n) ((truncV (Num.const k) (V.root M)).mem (V.const C))
    (fun q hq => (finish w n B q).trans (e _ hq)) (i:=k) ?_ h hr
  · have f : trunc k r = r := tup_ext w (truncate w hr (refl k)) hr
      (fun _ hm => trunc_read _ hm)
    rwa [f] at q
  intro j le hj y hy z hz
  have a₁ := truncate w (extend w hy (v _ hj).1 hz) (ll le (le_of_lt (next j)))
  have f := tup_ext w a₁ (truncate w hy le) (fun t ht => by
    rw [trunc_read _ ht,trunc_read _ ht,snoc_read _ _ (tll ht le)])
  rw [f]

theorem single_at (v : Valid w n) (l : i < n) {P : M.obj → Prop}
    (d : D (base M) (fun q => P (read M q i.v)))
    (e : ∀ q, At w n q → (M.mem q B ↔ P (read M q i.v))) :
    Holds w n B 0 M.empty ↔ Big M (law w i) P := by
  have u := (v i l).2
  apply skip v (le_of_lt l) (R:=fun _ => Big M (law w i) P) _ _ _ (zle _) (empty_at w)
  · by_cases g : Big M (law w i) P
    · exact ((V.const M.empty).eq (V.const M.empty)).congr (fun _ => iff_of_true rfl g)
    · exact ((V.const M.empty).eq (V.const M.empty)).neg.congr
        (fun _ => iff_of_false (fun h => h rfl) g)
  · intro q hq
    rw [step w v l hq]
    apply big_congr u
    intro z hz
    have k := skip (B:=B) v (refl n) d (fun x hx => (finish w n B x).trans (e x hx))
      (i:=S i) (by
        intro j hj _ r _ t _
        rw [snoc_read _ _ (Sle.mp hj)]) (Sle.mpr l) (extend w hq (v _ l).1 hz)
    rwa [snoc_last] at k
  · exact fun _ _ _ _ _ _ _ => Iff.rfl

theorem pair_at (v : Valid w n) (h : i < j) (l : j < n)
    {P : M.obj → M.obj → Prop}
    (d : ∀ {Δ : Type u} {G : Ctx M Δ} {f g : Δ → M.obj},
      V G f → V G g → D G (fun a => P (f a) (g a)))
    (e : ∀ q, At w n q → (M.mem q B ↔ P (read M q i.v) (read M q j.v))) :
    Holds w n B 0 M.empty ↔
      Big M (law w i) (fun x => Big M (law w j) (fun y => P x y)) := by
  have inner : D (base M) (fun q => P (read M q i.v) (read M q j.v)) := by
    exact d ((V.root M).rd (V.const _)) ((V.root M).rd (V.const _))
  have mid : D (base M) (fun q => Big M (law w j) (P (read M q i.v))) := by
    apply IU882.dBig
    exact d ((V.root M).up.rd (V.const _)) (V.last _)
  obtain ⟨E,m⟩ := sep (tuples w (S i)) mid
  apply Iff.trans (b:=Holds w (S i) E 0 M.empty)
  · apply compare_at v (Sle.mpr (trans h l)) _ (zle _) (empty_at w)
    intro p hp
    rw [m,and_iff_right ((mem_tuples w _ _).mpr hp)]
    apply skip v (le_of_lt l) mid _ _ (Sle.mpr h) hp
    · intro q hq
      rw [step w v l hq]
      apply big_congr (v j l).2
      intro z hz
      have k := skip (B:=B) v (refl n) inner (fun r hr => (finish w n B r).trans (e r hr))
        (i:=S j) (by
          intro a ha _ r _ t _
          rw [snoc_read _ _ (trans h (Sle.mp ha)),snoc_read _ _ (Sle.mp ha)])
        (Sle.mpr l) (extend w hq (v _ l).1 hz)
      rwa [snoc_read _ _ h,snoc_last] at k
    · intro a ha _ r _ t _
      rw [snoc_read _ _ (Sle.mp ha)]
  · exact single_at (P:=fun x => Big M (law w j) (P x))
      (valid_le v (Sle.mpr (trans h l))) (next i) mid
      (fun r hr => (m r).trans (and_iff_right ((mem_tuples w _ _).mpr hr)))

end IU891.Ordered
