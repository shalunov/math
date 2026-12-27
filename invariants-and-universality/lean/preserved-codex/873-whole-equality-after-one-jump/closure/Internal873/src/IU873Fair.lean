import IU873Budget
/-! Equivalent open budgets in IU881 and IU821FO. No countable choice
is used for a single budget. AD selects the rows of a simultaneous bank. -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1600000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}


variable {F : N M → Real M → Prop} {P : Real M → Prop} {k : N M}

theorem pack_stages (d : ChoiceDef M F) (l : ∀ n, Local n (F n))
    (m : ∀ {i j}, i ≤ j → ∀ a, F i a → F j a) :
    ∃ E : Real M, ∀ j n a, stage E j n a ↔ F n a := by
  let w := (Num.norm (V.root M)).hi
  obtain ⟨E,e⟩ := mark_set (fun _ u => F (lo u) (unword u)) (d w.lo (unwordD w))
  refine ⟨E,fun j n a => ⟨?_,?_⟩⟩
  · rintro ⟨v,t,r,h⟩
    exact m t a (l (lo v) _ _ ((unword_cyl v).same h) ((e _ _).mp r))
  · intro h
    have v : lo (Cyl a n) = n := lo_tab _ _
    refine ⟨Cyl a n,.inl v,(e _ _).mpr ?_,own _ _⟩
    rw [v]
    exact l _ _ _ (agreeCyl (unword_cyl _)) h

theorem pack_thin (d : ChoiceDef M F) (l : ∀ n, Local n (F n))
    (m : ∀ {i j}, i ≤ j → ∀ a, F i a → F j a)
    (b : ∀ n, stretch (size (F n) n) k ≤ pow n)
    (c : ∀ a, P a → ∃ n, F n a) : Thin P k := by
  obtain ⟨E,e⟩ := pack_stages d l m
  refine ⟨E,(bound_iff _ _).mpr ?_,fun a h => ?_⟩
  · intro n
    have r : stage E k n = F n := funext fun a => propext (e _ _ a)
    change stretch (size (stage E k n) n) k ≤ _
    rw [r]
    exact b n
  · obtain ⟨n,t⟩ := c a h
    exact stage_open _ ((e _ n a).mpr t)

theorem test_scaled {O : M.obj} (b : budget M O k) (n : N M) :
    stretch (size (test O n) n) k ≤ pow n := by
  rw [← size_scale (testR _ _) (testL _ _),comm n k]
  refine ll (size_mono (testR _ _) (testR O (plus k n)) _ ?_) (test_cost b n)
  rintro a ⟨j,u,v⟩
  exact ⟨j,ll u (leQ _ _),v⟩

theorem thin_iff_budget (P : Real M → Prop) (k : N M) :
    Thin P k ↔ ∃ O, budget M O k ∧ ∀ a, P a → ∃ n, hit M O a.v n := by
  refine ⟨thin_to_cover,?_⟩
  rintro ⟨O,b,e⟩
  refine pack_thin (F:=test O) (fun i a => testD _ i a) (testL O)
    (fun t _ ⟨j,l,h⟩ => ⟨j,ll l t,h⟩) (test_scaled b) ?_
  intro a h
  obtain ⟨n,t⟩ := e a h
  exact ⟨n,n,refl _,t⟩

theorem fair_iff (P : Real M → Prop) :
    Fair M P ↔ ∀ k, Thin (fun a => ¬ P a) k :=
  forall_congr' fun k => (thin_iff_budget _ k).symm

theorem small_fair {E : Real M} (s : Small E) (h : ∀ a, ¬ AllOpen E a → P a) :
    Fair M P :=
  (fair_iff _).mpr fun k => ⟨E,s k,fun _ p => byContradiction fun t => p (h _ (fun u => t (u k)))⟩

theorem fair_bank (ad : AD M) (d : Region M P) :
    Fair M P ↔ ∃ E : Real M, Small E ∧ ∀ a, ¬ AllOpen E a → P a := by
  refine ⟨fun h => ?_,fun ⟨_,s,g⟩ => small_fair s g⟩
  have r : ChoiceDef M (fun _ a => ¬P a) := fun _ v => (d v).neg
  obtain ⟨G,g⟩ := real_choice (P:=fun k => Cost (fun a => ¬P a) k) ad
    (fun i v => costD (F:=fun _ a => ¬P a) r i i v) ((fair_iff _).mp h)
  let u := Num.norm (V.root M)
  obtain ⟨E,e⟩ := mark_set (fun i w => Mark (IU821FO.entry M G i) i w)
    (markD (entryD (V.const _) u.lo) u.lo u.hi)
  refine ⟨E,(small_iff _).mpr ?_,fun a v => byContradiction fun t => v (fun i => ?_)⟩
  · intro i n
    have eq : Hit E i n = Hit (IU821FO.entry M G i) i n := by funext w; simp only [Hit,e]
    rw [charge,eq]; exact (bound_iff _ _).mp (g i).1 n
  obtain ⟨w,f,c⟩ := (g i).2 _ t
  exact ⟨w,(e _ _).mpr f,c⟩

theorem fair_mono {Q : Real M → Prop} (h : Fair M P) (d : ∀ a, P a → Q a) :
    Fair M Q :=
  (fair_iff _).mpr fun k => ((fair_iff _).mp h k).sub fun a u v => u (d a v)

theorem fair_both {Q : Real M → Prop} (h : Fair M P) (g : Fair M Q) :
    Fair M (fun a => P a ∧ Q a) := by
  apply (fair_iff _).mpr
  intro j
  apply (((fair_iff _).mp h (S j)).either ((fair_iff _).mp g (S j))).sub
  intro a e
  exact or_iff_not_imp_left.mpr fun p q => e ⟨not_not.mp p,q⟩

end IU873
