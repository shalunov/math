import IUPatterns
/-!
Partitions and colored sets (CJMST, Lemma 3.1). One may detect
stabilization of the classes met by a ball without ever forming the
space of equivalence classes, even in the measurability argument.
-/
noncomputable section
open scoped Classical
open SimpleGraph GH Finset MedianCore
namespace IUMedian
universe u
variable {X : Type u} {G : SimpleGraph X}

open Weiss
variable {r b D : ℕ} {E : X → X → Prop} {x y : X}

/-- The class list remains unchanged across two consecutive radii. -/
def layer (G : SimpleGraph X) (E : X → X → Prop) (r : ℕ) (i : Fin (D+1)) :=
  {x | ∀ y, Near G ((i.val+1)*r+r) x y → ∃ z, Near G ((i.val+1)*r) x z ∧ E y z}

def CoverLE (G : SimpleGraph X) (D : ℕ) :=
  ∀ r : ℕ, 0 < r → ∃ (b : ℕ) (c : X → Fin (D+1)), ∀ i, Bound G r {x | c x = i} b

theorem layer_cover (e : Partition G D ((D+2)*r) b E) (x : X) :
    ∃ i : Fin (D+1), x ∈ layer G E r i := by
  by_contra hn
  have aux (k : ℕ) (hk : k ≤ D+1) :
      ∃ A : Finset X, k+1 = A.card ∧ (∀ y ∈ A, Near G ((k+1)*r) x y) ∧
        (∀ y ∈ A, ∀ z ∈ A, E y z → y = z) := by
    induction k with
    | zero =>
      exact ⟨{x},by simp,by simp [near_self],by simp⟩
    | succ k ih =>
      obtain ⟨A,c,h,t⟩ := ih (by omega)
      have v : ¬ x ∈ layer G E r (⟨k,hk⟩ : Fin (D+1)) := fun v => hn ⟨_,v⟩
      simp only [layer,Set.mem_ofPred_eq] at v
      push Not at v
      obtain ⟨y,hy,z⟩ := v
      have yn : y ∉ A := fun a => z _ (h y a) (e.eqv.refl _)
      refine ⟨insert y A,by rw [card_insert_of_notMem yn,c],?_,?_⟩
      · intro w hw
        rw [Nat.succ_mul]
        exact (mem_insert.mp hw).elim (fun t => t.symm ▸ hy)
          (fun a => near_mono (h _ a) (Nat.le_add_right _ _))
      · intro u hu w hw p
        rcases mem_insert.mp hu with hu'|hu' <;> rcases mem_insert.mp hw with hw'|hw'
        · exact hu'.trans hw'.symm
        · exact (z _ (h w hw') (hu' ▸ p)).elim
        · exact (z _ (h u hu') (hw' ▸ e.eqv.symm p)).elim
        · exact t _ hu' _ hw' p
  obtain ⟨A,c,h,t⟩ := aux (D+1) le_rfl
  have := e.mult x A h t
  omega

theorem layer_bound (e : Partition G D ((D+2)*r) b E) (i : Fin (D+1)) :
    Bound G r (layer G E r i) (b + (D+1)*r) := by
  intro x y f
  let m := (i.val+1)*r
  have aux : ∃ z, Near G m y z ∧ E x z := by
    induction f with
    | start => exact ⟨x,near_self _ _ _,e.eqv.refl x⟩
    | @step u w f l hw ih =>
      obtain ⟨z,hz,e₁⟩ := ih
      obtain ⟨t,ht,e₂⟩ := hw z (near_mono (near_add (near_symm l) hz)
        (by unfold m; omega))
      exact ⟨t,ht,e.eqv.trans e₁ e₂⟩
  obtain ⟨z,hz,h⟩ := aux
  exact near_add (e.bounded _ _ h) (near_mono (near_symm hz) (Nat.mul_le_mul_right _ i.isLt))

theorem AsdimLE.colors (a : AsdimLE G D) : CoverLE G D := by
  intro r hr
  obtain ⟨b,E,e⟩ := a ((D+2)*r) (Nat.mul_pos (by omega) hr)
  choose c hc using layer_cover e
  exact ⟨_,c,fun i _ _ t => layer_bound e i (t.mono (fun z hz => by
    change c z = i at hz
    exact hz ▸ hc z) le_rfl)⟩

variable [MeasurableSpace X]

def BCoverLE (G : SimpleGraph X) (D : ℕ) :=
  ∀ r : ℕ, 0 < r → ∃ (S : Fin (D+1) → Set X) (b : ℕ),
    (∀ i, MeasurableSet (S i)) ∧ (∀ x, ∃ i, x ∈ S i) ∧ ∀ i, Bound G r (S i) b

variable [StandardBorelSpace X]

theorem layer_Borel (B : BG G) (e : BorelRel E) (i : Fin (D+1)) :
    MeasurableSet (layer G E r i) := by
  let t := (i.val+1)*r
  have a : BorelRel (fun x y => ∃ z, Near G t x z ∧ E y z) := by
    exact Quant.ex B.quant (v:=Prod.fst) measurable_fst
      (P:=fun (p : X × X) z => Near G t p.1 z ∧ E p.2 z)
      (fun _ _ h => near_reach h.1)
      (((B.near t).pull measurable_fst.fst measurable_snd).and
        (e.pull measurable_fst.snd measurable_snd))
  have b : Borel (fun x => ∃ y, Near G (t+r) x y ∧ ¬ (∃ z, Near G t x z ∧ E y z)) :=
    Quant.ex B.quant (v:=id) measurable_id
      (P:=fun x y => Near G (t+r) x y ∧ ¬ (∃ z, Near G t x z ∧ E y z))
      (fun _ _ h => near_reach h.1) (Borel.and (B.near _) (Borel.not a))
  exact b.not.congr fun _ => by simp [t]

theorem BAsdimLE.cover (B : BG G) (a : BAsdimLE G D) : BCoverLE G D := by
  intro r hr
  obtain ⟨b,E,me,e⟩ := a ((D+2)*r) (Nat.mul_pos (by omega) hr)
  exact ⟨layer G E r,_,fun i => layer_Borel B me i,layer_cover e,layer_bound e⟩

omit [StandardBorelSpace X] in
theorem chooseIndex {I : Type*} [Countable I] [Nonempty I] [MeasurableSpace I]
    {p : I → X → Prop} (m : ∀ i, Borel (p i)) (h : ∀ x, ∃ i, p i x) :
    ∃ c : X → I, Measurable c ∧ ∀ x, p (c x) x := by
  obtain ⟨f,hf⟩ := exists_surjective_nat I
  have t (x : X) : ∃ n, p (f n) x := by
    obtain ⟨i,hi⟩ := h x
    obtain ⟨n,rfl⟩ := hf i
    exact ⟨n,hi⟩
  exact ⟨fun x => f (Nat.find (t x)),
    (measurable_of_countable f).comp (measurable_find t (fun n => m (f n))),
    fun x => Nat.find_spec (t x)⟩

theorem make_partition (B : BG G) {S : Fin (D+1) → Set X}
    (ms : ∀ i, MeasurableSet (S i)) (cv : ∀ x, ∃ i, x ∈ S i)
    (bd : ∀ i, Bound G (r+r) (S i) b) :
    ∃ E, BorelRel E ∧ Partition G D r b E := by
  obtain ⟨c,mc,hc⟩ := chooseIndex (p:=fun i x => x ∈ S i) ms cv
  refine ⟨clusters G r c,?_,cluster_partition (fun i _ _ f => bd i (f.mono ?_ le_rfl))⟩
  · exact borel_ex fun i => B.chains _ (measurableSet_eq_fun mc (measurable_const (a:=i)))
  · intro x h
    change c x = i at h
    exact h ▸ hc x

theorem BCoverLE.partition (B : BG G) (a : BCoverLE G D) : BAsdimLE G D := by
  intro r hr
  obtain ⟨S,b,ms,cv,bd⟩ := a (r+r) (by omega)
  exact ⟨b,make_partition B ms cv bd⟩

end IUMedian
