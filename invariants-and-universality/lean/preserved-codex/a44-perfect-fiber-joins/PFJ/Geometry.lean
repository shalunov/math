import PFJ.Degrees
import PFJ.FiniteLaw

/-!
# Finite-prefix hyperedges for all thresholds

For each level n, a slot consists of a bit index at most n and an
ordered injection of the k vertices into the length-n words. Pair n
with the slot's finite index. Unused natural numbers have no incidences.
Repeating bits at arbitrarily high levels lets the decoder use just the
addresses of the observed face and its own observed field.
-/

open InvariantsUniversality.JPCube (Cantor)
open PFJ.Cyclic Function Filter Set
open scoped Classical Topology

noncomputable section
namespace PFJ.Geo

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Slot (k n : ℕ) := Fin (n+1) × (Fin k ↪ Word n)
abbrev Edge (k : ℕ) := Σ n : ℕ, Slot k n
abbrev Field (k : ℕ) := ℕ → Fin k → Fin 8

variable {k n : ℕ} {I : Type} [Fintype I]

def pref (n : ℕ) (z : Cantor) : Word n := fun i => z i.val

def code (n : ℕ) (d : Slot k n) : ℕ := Nat.pair n (Fintype.equivFin _ d).val

def edge (k e : ℕ) : Option (Edge k) :=
  match Nat.unpair e with
  | (n, r) =>
    if h : r < Fintype.card (Slot k n) then
      some ⟨n, (Fintype.equivFin _).symm ⟨r,h⟩⟩
    else none

@[simp] theorem edge_code (d : Slot k n) : edge k (code n d) = some ⟨n,d⟩ := by
  unfold edge code
  rw [Nat.unpair_pair]
  simp
  simpa using (Fintype.equivFin _ d).isLt

theorem code_of_edge {e : ℕ} {d : Slot k n} (h : edge k e = some ⟨n,d⟩) :
    code n d = e := by
  have ht := Nat.pair_unpair e
  unfold edge at h
  cases hp : Nat.unpair e with
  | mk a r =>
    rw [hp] at h ht
    dsimp only at h ht
    split at h
    · cases h
      simp only [code, Equiv.apply_symm_apply]
      exact ht
    · contradiction

/-- The bit coded at a slot. Inactive slots have value zero by convention. -/
def bit (k e : ℕ) : ℕ :=
  match edge k e with
  | some ⟨_, d⟩ => d.1.val
  | none => 0

def sees (z : Cantor) (e : ℕ) (i : Fin k) : Bool :=
  match edge k e with
  | some ⟨n,d⟩ => decide (pref n z = d.2 i)
  | none => false

def mask (z : I → Cantor) (e : ℕ) (i : Fin k) : Bool :=
  decide (∃ j, sees (z j) e i = true)

@[simp] theorem bit_code (d : Slot k n) : bit k (code n d) = d.1.val := by
  simp [bit]

@[simp] theorem sees_code (z : Cantor) (d : Slot k n) (i : Fin k) :
    sees z (code n d) i = true ↔ pref n z = d.2 i := by
  simp [sees]

theorem mask_iff (z : I → Cantor) (e : ℕ) (i : Fin k) :
    mask z e i = true ↔ ∃ j, sees (z j) e i = true := by
  simp [mask]

theorem sees_continuous (e : ℕ) (i : Fin k) :
    Continuous (fun z : Cantor => sees z e i) := by
  unfold sees
  cases edge k e with
  | none => exact continuous_const
  | some d =>
    rcases d with ⟨n, d⟩
    have hp : Continuous (pref n) := continuous_pi fun j => continuous_apply j.val
    exact (continuous_of_discreteTopology
      (f := fun v : Word n => decide (v = d.2 i))).comp hp

theorem mask_continuous (e : ℕ) (i : Fin k) :
    Continuous (fun z : I → Cantor => mask z e i) := by
  have hp : Continuous (fun z : I → Cantor => fun j => sees (z j) e i) :=
    continuous_pi fun j => (sees_continuous e i).comp (continuous_apply j)
  exact (continuous_of_discreteTopology
    (f := fun v : I → Bool => decide (∃ j, v j = true))).comp hp

theorem continuous_sees (k : ℕ) : Continuous (sees (k := k)) :=
  continuous_pi fun e => continuous_pi fun i => sees_continuous e i

theorem continuous_mask (k : ℕ) : Continuous (mask (I := I) (k := k)) :=
  continuous_pi fun e => continuous_pi fun i => mask_continuous e i

private theorem continuous_joint {A D : Type} [TopologicalSpace A] [TopologicalSpace D]
    [DiscreteTopology D] {f : A → D → Bool} (h : ∀ d, Continuous (fun a => f a d)) :
    Continuous (uncurry f) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hd : ∀ᶠ q : A × D in 𝓝 p, q.2 = p.2 :=
    continuous_snd.continuousAt ((isOpen_discrete {p.2}).mem_nhds rfl)
  exact ((h p.2).comp continuous_fst).continuousAt.congr
    (hd.mono fun q hq => show f q.1 p.2 = f q.1 q.2 by rw [hq])

theorem joint_sees (k : ℕ) :
    Continuous (fun p : Cantor × ℕ × Fin k => sees p.1 p.2.1 p.2.2) :=
  continuous_joint (f := fun (z : Cantor) (d : ℕ × Fin k) => sees z d.1 d.2) fun d => sees_continuous d.1 d.2

theorem joint_mask (k : ℕ) :
    Continuous (fun p : (I → Cantor) × ℕ × Fin k => mask p.1 p.2.1 p.2.2) :=
  continuous_joint (f := fun (z : I → Cantor) (d : ℕ × Fin k) => mask z d.1 d.2) fun d => mask_continuous d.1 d.2

/-- A branch cannot supply two positions on the same edge. -/
theorem sees_unique {x : Cantor} {e : ℕ} {i j : Fin k} (hi : sees x e i = true)
    (hj : sees x e j = true) : i = j := by
  unfold sees at hi hj
  cases he : edge k e with
  | none => simp [he] at hi
  | some d =>
    rcases d with ⟨n,d⟩
    simp only [he, decide_eq_true_eq] at hi hj
    exact d.2.injective (hi.symm.trans hj)

theorem full_card (z : I → Cantor) (e : ℕ) (h : ∀ i : Fin k, mask z e i = true) :
    k ≤ Fintype.card I := by
  choose f hf using fun i => (mask_iff z e i).mp (h i)
  have hi : Injective f := by
    intro i j he
    apply sees_unique (hf i)
    rw [he]
    exact hf j
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hi

theorem pref_eventually {x y : Cantor} (h : x ≠ y) :
    ∀ᶠ n in atTop, pref n x ≠ pref n y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  filter_upwards [eventually_gt_atTop i] with n hn he
  exact hi (congrFun he ⟨i, hn⟩)

theorem pref_injective {z : I → Cantor} (hz : Injective z) :
    ∀ᶠ n in atTop, Injective (pref n ∘ z) := by
  have h : ∀ᶠ n in atTop, ∀ i j, pref n (z i) = pref n (z j) → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : i = j
    · exact Eventually.of_forall fun _ _ => he
    exact (pref_eventually (hz.ne he)).mono fun _ hne h' => (hne h').elim
  exact h.mono fun _ hn i j => hn i j

/-- Every requested bit has fully visible copies arbitrarily far out. -/
theorem full_above {z : I → Cantor} (hz : Injective z) (hk : k ≤ Fintype.card I)
    (j N : ℕ) : ∃ e ≥ N, bit k e = j ∧ ∀ i : Fin k, mask z e i = true := by
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card I by rwa [Fintype.card_fin])
  obtain ⟨n, hn, hj, hN⟩ :=
    ((pref_injective hz).and ((eventually_ge_atTop j).and (eventually_ge_atTop N))).exists
  let d : Slot k n := (⟨j, Nat.lt_succ_of_le hj⟩, ⟨(pref n ∘ z) ∘ f, hn.comp f.injective⟩)
  refine ⟨code n d, hN.trans (Nat.left_le_pair _ _), bit_code d, ?_⟩
  intro i
  exact (mask_iff _ _ _).mpr ⟨f i, (sees_code _ _ _).mpr rfl⟩

theorem full_exists {z : I → Cantor} (hz : Injective z) (hk : k ≤ Fintype.card I)
    (j : ℕ) : ∃ e, bit k e = j ∧ ∀ i : Fin k, mask z e i = true := by
  obtain ⟨e, -, he⟩ := full_above hz hk j 0
  exact ⟨e, he⟩

/-- At any large level, swap one entry of an arbitrary k-edge to include
the given branch. This does not require the other addresses to be distinct. -/
theorem mask_active [Nonempty I] (z : I → Cantor) (hk : 2 ≤ k) (N : ℕ) :
    ∃ e ≥ N, ∃ i : Fin k, mask z e i = true := by
  let n := N + k
  have hc : Fintype.card (Fin k) ≤ Fintype.card (Word n) := by
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le
  obtain ⟨g⟩ := Embedding.nonempty_of_card_le hc
  let i : Fin k := ⟨0, by omega⟩
  let x : I := Classical.choice inferInstance
  let s := Equiv.swap (g i) (pref n (z x))
  let d : Slot k n := (⟨0, by omega⟩, g.trans s.toEmbedding)
  refine ⟨code n d, (Nat.le_add_right N k).trans (Nat.left_le_pair _ _), i,
    (mask_iff _ _ _).mpr ⟨x, (sees_code _ _ _).mpr ?_⟩⟩
  exact (Equiv.swap_apply_left (g i) (pref n (z x))).symm

theorem mask_infinite [Nonempty I] (z : I → Cantor) (hk : 2 ≤ k) :
    {e : ℕ | ∃ i : Fin k, mask z e i = true}.Infinite := by
  apply infinite_of_forall_exists_gt
  intro N
  obtain ⟨e, he, hi⟩ := mask_active z hk (N+1)
  exact ⟨e, hi, he⟩

theorem sees_eventually {x y : Cantor} (h : x ≠ y) :
    ∀ᶠ e in atTop, ∀ i : Fin k, sees x e i = true → sees y e i = false := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (pref_eventually h)
  let bad := ⋃ n : Fin N, range (fun d : Slot k n.val => code n.val d)
  have hf : bad.Finite := finite_iUnion fun n => finite_range _
  obtain ⟨a, ha⟩ := hf.bddAbove
  filter_upwards [eventually_gt_atTop a] with e he i hxi
  unfold sees at *
  cases hh : edge k e with
  | none => rfl
  | some d =>
    rcases d with ⟨n,d⟩
    have hn : N ≤ n := by
      by_contra! hk
      exact he.not_ge (ha (mem_iUnion.mpr ⟨⟨n,hk⟩, d, code_of_edge hh⟩))
    rw [hh] at hxi
    simp only [decide_eq_true_eq] at hxi
    simp only [decide_eq_false_iff_not]
    exact fun hy => hN n hn (hxi.trans hy.symm)


/-- Test the finite condition that edge e can reveal bit j on this face. -/
def Reveals (k : ℕ) (z : I → Cantor) (j e : ℕ) : Prop :=
  bit k e = j ∧ ∀ i : Fin k, mask z e i = true

/-- Search up to the first fully observed edge for the requested bit. The
fallback is irrelevant on the decoding domain. -/
def firstEdge (k : ℕ) (z : I → Cantor) (j : ℕ) : ℕ :=
  if h : ∃ e, Reveals k z j e then Nat.find h else 0

theorem firstEdge_spec {z : I → Cantor} (hz : Injective z) (hk : k ≤ Fintype.card I) (j : ℕ) :
    Reveals k z j (firstEdge k z j) := by
  have h : ∃ e, Reveals k z j e := full_exists hz hk j
  rw [firstEdge, dite_eq_left h]
  exact Nat.find_spec h

theorem firstEdge_near {z : I → Cantor} (hz : Injective z) (hk : k ≤ Fintype.card I) (j : ℕ) :
    ∀ᶠ y in 𝓝 z, firstEdge k y j = firstEdge k z j := by
  have h : ∃ e, Reveals k z j e := full_exists hz hk j
  have hm : ∀ᶠ y in 𝓝 z, ∀ e ∈ Iic (Nat.find h), ∀ i : Fin k, mask y e i = mask z e i := by
    refine (eventually_all_finite (finite_Iic _)).mpr fun e _ => eventually_all.mpr fun i => ?_
    exact (mask_continuous e i).continuousAt ((isOpen_discrete {mask z e i}).mem_nhds rfl)
  filter_upwards [hm] with y hy
  have hp : ∀ e ≤ Nat.find h, Reveals k z j e ↔ Reveals k y j e := by
    intro e he
    simp only [Reveals, hy e he]
  have hx := Nat.find_spec h
  have h' : ∃ e, Reveals k y j e := ⟨_, (hp _ le_rfl).mp hx⟩
  rw [firstEdge, dite_eq_left h', firstEdge, dite_eq_left h]
  exact (Nat.find_congr hx hp).symm

def decode (p : (I → Cantor) × Field k) : Cantor :=
  fun j => secret (total (p.2 (firstEdge k p.1 j)))

theorem decode_continuousAt (hk : k ≤ Fintype.card I) {p : (I → Cantor) × Field k}
    (hp : Injective p.1) : ContinuousAt decode p := by
  apply continuousAt_pi.mpr
  intro j
  have h : ∀ᶠ q : (I → Cantor) × Field k in 𝓝 p, firstEdge k q.1 j = firstEdge k p.1 j :=
    continuous_fst.continuousAt (firstEdge_near hp hk j)
  have hc : Continuous (fun q : (I → Cantor) × Field k =>
      secret (total (q.2 (firstEdge k p.1 j)))) :=
    (continuous_of_discreteTopology (f := fun v : Fin k → G => secret (total v))).comp
      ((continuous_apply _).comp continuous_snd)
  exact hc.continuousAt.congr (h.mono fun q he => by simp only [decode, he])

theorem decode_continuousOn (hk : k ≤ Fintype.card I) :
    ContinuousOn (decode (I := I) (k := k)) {p | Injective p.1} :=
  fun _ hp => (decode_continuousAt hk hp).continuousWithinAt

theorem decode_eq {z : I → Cantor} (hz : Injective z) (hk : k ≤ Fintype.card I)
    (β : Cantor) (x y : Field k) (hl : ∀ e, secret (total (x e)) = β (bit k e))
    (hy : ∀ e i, mask z e i = true → y e i = x e i) : decode (z,y) = β := by
  funext j
  have h := firstEdge_spec hz hk j
  have hxy : y (firstEdge k z j) = x (firstEdge k z j) := funext fun i => hy _ i (h.2 i)
  simp only [decode, hxy, hl, h.1]

theorem decode_legal {z : I → Cantor} (hz : Injective z) (hk : k ≤ Fintype.card I)
    (β : Cantor) (x : ∀ e, Legal (Fin k) (β (bit k e)) 0) (y : Field k)
    (hy : ∀ e i, mask z e i = true → y e i = (x e).1 i) : decode (z,y) = β :=
  decode_eq hz hk β (fun e => (x e).1) y (fun e => by simpa using (x e).2) hy

end PFJ.Geo
