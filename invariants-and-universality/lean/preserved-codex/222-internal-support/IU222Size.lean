import IU222Block
open IU16410 IU823FO IU823FO.Machine
noncomputable section
namespace IU222FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}

variable {I F a H b r d : M.obj}

def Len (M : Model.{u}) (B : M.obj) (n : N M) := ∃ e, RunsThrough M B e n

def Size (M : Model.{u}) (B : M.obj) (n : N M) := Smallest (Len M B) n

def card (M : Model.{u}) (B : M.obj) :=
  asN M (pick M.empty (fun z => ∃ n : N M, z = n.v ∧ Size M B n))

theorem d_size {f : Γ → M.obj} {i : Γ → N M} (p : V A f) (e : Num A i) :
    D A (fun t => Size M (f t) (i t)) := by unfold Size Smallest Len RunsThrough; fo

theorem d_card {f : Γ → M.obj} (p : V A f) : Num A (fun t => card M (f t)) := by
  apply Num.norm
  apply V.pick (r:=fun t z => ∃ n : N M, z = n.v ∧ Size M (f t) n) (V.const _)
  repeat' first | with_reducible apply d_size | fo1

theorem card_spec {B : M.obj} (h : FiniteIn M B) : Size M B (card M B) := by
  obtain ⟨n,e⟩ := least (P:=Len M B) (by unfold Len RunsThrough; fo) h
  have d : pick M.empty (fun z => ∃ j : N M, z = j.v ∧ Size M B j) = n.v := by
    apply pick_spec (p:=fun z => ∃ j : N M, z = j.v ∧ Size M B j) ⟨n,rfl,e⟩
    rintro _ ⟨j,rfl,hj⟩
    exact congrArg _ (Smallest.eq hj e)
  rwa [card,d,asN_v]

theorem card_nonempty {B : M.obj} (h : FiniteIn M B) :
    (∃ z, M.mem z B) ↔ 0 < card M B := by
  obtain ⟨e,k⟩ := (card_spec h).1
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨i,hi,_⟩ := (k z).mp hz
    exact llt (zle _) hi
  · intro v
    exact ⟨_,(k _).mpr ⟨0,v,rfl⟩⟩

/-- Minimal internal lengths give genuine bijections, including at
    nonstandard lengths. Remove a repeated slot by moving the last one. -/
theorem size_bijection {B : M.obj} {n : N M} (h : Size M B n) :
    ∃ e, RunsThrough M B e n ∧ ∀ i j, i < n → j < n → read M e i.v = read M e j.v → i = j := by
  obtain ⟨e,k⟩ := h.1
  refine ⟨e,k,?_⟩
  rcases casesN n with rfl|⟨m,rfl⟩
  · exact fun _ _ hi => (lt0 _ hi).elim
  have nodup (i j : N M) (a : i < j) (b : j < S m) (eq : read M e i.v = read M e j.v) : False := by
    obtain ⟨s,u⟩ := seq_exists M (f:=fun t => if t=j then read M e m.v else read M e t.v)
      (by fu)
    apply h.2 m (next m)
    refine ⟨s,fun z => (k z).trans ?_⟩
    constructor
    · rintro ⟨t,ht,rfl⟩
      by_cases hj : t=j
      · subst t
        exact ⟨i,tll a (ltS.mp b),by rw [u,ite_eq_right (ne_of_lt a),eq]⟩
      rcases ltS.mp ht with rfl|v
      · have hl := (ltS.mp b).resolve_left (Ne.symm hj)
        exact ⟨j,hl,by rw [u,ite_eq_left rfl]⟩
      · exact ⟨t,v,by rw [u,ite_eq_right hj]⟩
    · rintro ⟨t,ht,rfl⟩
      rw [u]
      split
      next => exact ⟨m,next _,rfl⟩
      next => exact ⟨t,trans ht (next _),rfl⟩
  intro i j hi hj q
  rcases total i j with (v|v)|v
  · exact v
  · exact (nodup i j v hj q).elim
  · exact (nodup j i v hi q.symm).elim

def stable (M : Model.{u}) (I a H F r : M.obj) :=
  ∀ n : N M, card M (value M I a H F r) = n ↔
    Typical M I (fun s => card M (value M I a H F s) = n)

syntax "fb1" : tactic
macro_rules
 | `(tactic| fb1) => `(tactic| first
   | with_reducible apply d_card | with_reducible apply d_block
   | with_reducible apply d_power | with_reducible apply d_blockMap | fl1)
macro "fb222" : tactic => `(tactic| repeat' fb1)

theorem stable_at (m : FairFacts M) (c : CountableIn M I)
    (a H : M.obj) (f : Head M I F) : Typical M I (stable M I a H F) := by
  let P := fun n r => card M (value M I a H F r) = asN M n
  have dd : D (base M).up (fun t => P t.1 t.2 ↔ Typical M I (P t.1)) := by
    unfold P value; fb222
  have t : Typical M I (fun r => ∀ n, M.mem n M.omega → (P n r ↔ Typical M I (P n))) := by
    apply m.simultaneous c (countable_omega M) _ dd
    intro n _
    have z := m.zero_one c (P n) (by unfold P value; fb222)
      (fun r s _ _ h => by
        have e : draw M F a r = draw M F a s :=
          draw_congr (fun i hi => tail_degree (h i (f.1 i hi)))
        unfold P value; rw [e])
    by_cases x : Typical M I (P n)
    · exact x.imp (fun _ _ u => iff_of_true u x)
    · exact (show Typical M I (fun r => ¬ P n r) from
        (z.resolve_left x).subset (fun _ _ q => byContradiction q)).imp
        (fun _ _ u => iff_of_false u x)
  apply t.imp
  intro r _ v n
  simpa only [P,asN_v] using v n.v n.ok

theorem stable_all (m : FairFacts M) (c : CountableIn M I)
    (a H : M.obj) :
    Typical M I (fun r => ∀ F, Head M I F → stable M I a H F r) :=
  all_heads m c (fun F r => stable M I a H F r) (by unfold stable value; fb222)
    (fun _ f => stable_at m c a H f)

theorem stable_eq {t : M.obj} (x : stable M I a H F r) (y : stable M I a H F t) :
    card M (value M I a H F r) = card M (value M I a H F t) :=
  (x _).mpr ((y _).mp rfl)
end IU222FO
