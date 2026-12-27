import IU881Fubini
/-! Inner closed witnesses for a single definable event. Request a
name for the truth value of its complement at bit zero. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}

open IU821FO
variable {p : Real M → Prop}

def question (M : Model.{u}) (p : Real M → Prop) :=
  cut M (twoTapes M) fun z => (bit (view M (second M z)) 0 = 1 ↔
    ¬ p (view M (first M z)))

theorem question_at (d : Region M p) (x y : Real M) :
    Rel (question M p) x y ↔ (bit y 0 = 1 ↔ ¬ p x) := by
  unfold Rel question
  have v := RV.view (secondV (V.root M))
  rw [mem_cut _ (((bitV v (Num.const 0)).eq (Num.const 1)).iff
    (d (RV.view (firstV (V.root _)))).neg),fst_pair,snd_pair,view_eq,view_eq,
    and_iff_right (show M.mem (M.ordered x.v y.v) (twoTapes M) from
      in_cross ((M.power_spec _ _).mpr x.sub) ((M.power_spec _ _).mpr y.sub))]

theorem question_total (d : Region M p) : Total M (question M p) := by
  intro x
  by_cases a : p x
  · refine ⟨zeroTape M,(question_at d _ _).mpr ?_⟩
    rw [← is_bit]
    exact iff_of_false (M.empty_spec _) (fun t => t a)
  · let y : Real M := ⟨M.omega,fun _ h => h⟩
    refine ⟨y,(question_at d _ _).mpr ?_⟩
    exact iff_of_true ((is_bit _ _).mp (0 : N M).ok) a

theorem compact_positive (ad : AD M) (d : Region M p) (pos : ¬ Fair M (fun x => ¬p x)) :
    ∃ U : Real M, ¬ Fair M (OpenAt U 0) ∧ ∀ x, ¬ OpenAt U 0 x → p x := by
  obtain ⟨G,g⟩ := best_pieces ad (question M p)
  have r := thin_to_fair (thin_residual ad (question_total d) g)
  apply Classical.byContradiction
  intro no
  let q := fun i : N M => fun x => Env M G i x ∨ ¬p x
  have v : dataD q := fun a b => (envD G a b).or (d b).neg
  have a (i) : Fair M (q i) := by
    obtain ⟨C,c⟩ := (g i).1
    let W := IU821FO.entry M G i
    obtain ⟨U,h⟩ := solo_open (P:=fun x => OpenAt W 0 x ∨ OpenAt C 0 x)
      (fun u => (openR _ _ u).or (openR _ _ u)) ((openO _ _).either (openO _ _))
    have t (x) : OpenAt U 0 x ↔ q i x := by
      rw [h]; unfold q Env
      by_cases e : OpenAt W 0 x
      · exact iff_of_true (.inl e) (.inl e)
      obtain ⟨y,u,l⟩ := c x e
      exact or_congr Iff.rfl ((l 0).symm.trans ((question_at d _ _).mp u))
    have e : Fair M (OpenAt U 0) := Classical.byContradiction fun neg =>
      no ⟨U,neg,fun x hx => Classical.byContradiction fun w => hx ((t _).mpr (.inr w))⟩
    exact e.mono fun x hx => (t x).mp hx
  exact pos (((fair_all ad v a).inter r).mono fun _ e u =>
    e.2 (fun i => (e.1 i).resolve_right (fun h => h u)))

def firstBits (m i : N M) := if i < m then ev i else S (ev i)

theorem firstBits_in (m : N M) : Inside (firstBits m) :=
  graph_exists (by unfold firstBits ev; fd)

theorem firstBits_inj (m i j : N M) (e : firstBits m i = firstBits m j) : i = j := by
  unfold firstBits at e
  split at e <;> split at e
  · exact ev_inj e
  · exact (ev_ne_odd _ _ e).elim
  · exact (ev_ne_odd _ _ e.symm).elim
  · exact odd_inj e

theorem prefix_agree (m : N M) (z : Real M) :
    Agree (selectBits (firstBits m) z) (frontTape z) m := by
  intro i h
  rw [select_bit (firstBits_in _),firstBits,ite_eq_left h,frontTape,select_bit (ev_in M)]

theorem prefix_tail (m : N M) (z : Real M) :
    ∀ i, m ≤ i → bit (selectBits (firstBits m) z) i = bit (backTape z) i := by
  intro i h
  rw [select_bit (firstBits_in _),firstBits,ite_eq_right (nlt h),backTape,select_bit (odd_in M)]

theorem small_pull {q : Fn M} (hq : Inside q) (inj : ∀ i j, q i = q j → i = j)
    (E : Real M) (b : Bound E k) :
    ∃ O, budget M O k ∧ ∀ z : Real M, OpenAt E k (selectBits q z) → ∃ l, hit M O z.v l := by
  let r := fun i j => j = q i
  have d : D (base M).up.up (fun a => r (asN M a.1.2) (asN M a.2)) :=
    (Num.norm (V.last _)).eq ((FnV.fixed hq).call (Num.norm (V.last _).up))
  have u : partialBij M (wiring M r) := by
    unfold partialBij; simp only [wiring_edge d,r]
    exact ⟨fun _ _ _ a b => a.trans b.symm,fun _ _ _ a b => inj _ _ (a.symm.trans b)⟩
  refine ⟨_,projected_budget u (numeric_bound b),fun z e => ?_⟩
  apply Classical.byContradiction; intro no
  obtain ⟨x,v,h⟩ := path_witness z no
  have w : x = selectBits q z := by
    apply Real.by_bit; intro i
    rw [select_bit hq]; unfold bit
    rw [v _ _ ((wiring_edge d i (q i)).mpr rfl)]
  apply h; rw [w]; exact from_open e

theorem decide_tail (ad : AD M) (d : Region M p)
    (tail : ∀ x y : Real M, ∀ n : N M, (∀ i, n ≤ i → bit x i = bit y i) → p x → p y) :
    Fair M p ∨ Fair M (fun x => ¬p x) := by
  by_cases h : Fair M (fun x => ¬p x)
  · exact .inr h
  obtain ⟨U,a,t⟩ := compact_positive ad d h
  have u : joint (fun x y => OpenAt U 0 x ∨ p y) := by
    intro k
    obtain ⟨m,E,b,g⟩ := truncate_open U k
    obtain ⟨O,c,v⟩ := small_pull (firstBits_in m) (firstBits_inj m) E b
    refine ⟨O,c,fun z hz => ?_⟩
    have s : OpenAt U 0 (selectBits (firstBits m) z) := by
      apply Classical.byContradiction; intro no
      exact hz (.inr (tail _ _ _ (prefix_tail m z) (t _ no)))
    exact v z ((g _ s).resolve_left (fun e => hz (.inl
      (stage_open _ (stageL _ _ _ _ _ (prefix_agree m z) e)))))
  have r := sections ad (p:=fun x y => OpenAt U 0 x ∨ p y)
    (fun x y => (openR _ _ x).or (d y)) u
  left
  apply Classical.byContradiction; intro no
  exact a (r.mono fun _ b => Classical.byContradiction fun ne =>
    no (b.mono fun _ e => e.resolve_left ne))

end IU881.Freeze
