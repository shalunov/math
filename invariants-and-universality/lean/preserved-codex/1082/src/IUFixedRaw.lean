import IUFixedPool

/-!
# Collecting the raw codes of a transitive model

Every raw tree has an injective description by a subset of ω. Its first
three rows identify the constructor, and its fourth row records all child
descriptions. This makes the internal power set of ω an adequate bound on
descriptions, independently of the ranks of the trees.

The validity test below checks each join for exact domain and unique
values. A valid graph can only contain actual raw trees, by induction on
the rank of its first coordinates. Conversely, for a ground tree the union
of valid graphs in a transitive cover contains its description. Separation
and functional Replacement then collect precisely the ground trees.
-/

set_option autoImplicit false
noncomputable section
namespace IU1082.Conventional

open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet

namespace Raw

def digit : Code → ℕ → Prop
  | .bit n, k => k.unpair.1 = 0 ∧ k.unpair.2 = n
  | .neg c, k => k.unpair.1 = 1 ∨ (k.unpair.1 = 3 ∧ digit c k.unpair.2)
  | .join s, k => k.unpair.1 = 2 ∨
      (k.unpair.1 = 3 ∧ digit (s k.unpair.2.unpair.1) k.unpair.2.unpair.2)

def description (c : Code) : ZFSet.{0} :=
  ZFSet.sep (fun i => ∃ k, i = nat k ∧ digit c k) ZFSet.omega

theorem subset_omega (c : Code) : description c ⊆ ZFSet.omega :=
  fun _ h => (mem_sep.mp h).1

theorem mem_description (c : Code) (k : ℕ) : nat k ∈ description c ↔ digit c k := by
  rw [description, mem_sep, and_iff_right (nat_omega k)]
  constructor
  · rintro ⟨n, he, hd⟩
    obtain rfl := nat_injective he
    exact hd
  · exact fun h => ⟨k, rfl, h⟩

theorem digit_injective (c d : Code) (h : ∀ k, digit c k ↔ digit d k) : c = d := by
  induction c generalizing d with
  | bit n =>
    have e := h (Nat.pair 0 n)
    cases d with
    | bit m => exact congrArg Code.bit (by simpa [digit] using e)
    | neg _ | join _ => simp [digit] at e
  | neg c ih =>
    have e := h (Nat.pair 1 0)
    cases d with
    | bit _ | join _ => simp [digit] at e
    | neg d =>
      refine congrArg Code.neg (ih d fun k => ?_)
      simpa [digit] using h (Nat.pair 3 k)
  | join s ih =>
    have e := h (Nat.pair 2 0)
    cases d with
    | bit _ | neg _ => simp [digit] at e
    | join t =>
      refine congrArg Code.join (funext fun i => ih i (t i) fun k => ?_)
      simpa [digit] using h (Nat.pair 3 (Nat.pair i k))

theorem description_injective : Function.Injective description := by
  intro c d he
  apply digit_injective
  intro k
  rw [← mem_description, ← mem_description, he]

local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both
local infixr:30 " ∨ₘ " => either
local infixr:25 " ⟹ₘ " => implies
local infix:20 " ⟺ₘ " => equiv

def params (body : Tm → Tm → Tm → Tm → Tm → Tm → Fm) : Formula :=
  (A fun w => A fun z => A fun o => A fun t => A fun d => A fun T =>
    body w z o t d T) 0

def bitF (w z T x y : Tm) : Fm :=
  Ab w fun a => Ab w fun b => Ab w fun n =>
    Pool.cell T a b n ⟹ₘ (n ∊ₘ y ⟺ₘ a ≐ₘ z ∧ₘ b ≐ₘ x)

def negF (w o d T v y : Tm) : Fm :=
  Ab w fun a => Ab w fun b => Ab w fun n =>
    Pool.cell T a b n ⟹ₘ (n ∊ₘ y ⟺ₘ a ≐ₘ o ∨ₘ (a ≐ₘ d ∧ₘ b ∊ₘ v))

def sliceF (w t d T i v y : Tm) : Fm :=
  Ab w fun a => Ab w fun k => Ab w fun b => Ab w fun n =>
    Pool.cell T i k b ⟹ₘ Pool.cell T a b n ⟹ₘ
      (n ∊ₘ y ⟺ₘ a ≐ₘ t ∨ₘ (a ≐ₘ d ∧ₘ k ∊ₘ v))

def joinF (w t d T F g y : Tm) : Fm :=
  (Ab g fun e => Eb w fun i => E fun u => e ≐ₘ pack i u) ∧ₘ
  Ab w fun i => E fun u => E fun v =>
    pack i u ∊ₘ g ∧ₘ (A fun r => pack i r ∊ₘ g ⟹ₘ r ≐ₘ u) ∧ₘ
    pack u v ∊ₘ F ∧ₘ sliceF w t d T i v y

def validF (w z o t d T F : Tm) : Fm :=
  Ab F fun e => E fun x => E fun y =>
    e ≐ₘ pack x y ∧ₘ (Ab y fun n => n ∊ₘ w) ∧ₘ
    ((x ∊ₘ w ∧ₘ bitF w z T x y) ∨ₘ
     (E fun u => E fun v =>
       x ≐ₘ pack z u ∧ₘ pack u v ∊ₘ F ∧ₘ negF w o d T v y) ∨ₘ
     E fun g => x ≐ₘ pack o g ∧ₘ joinF w t d T F g y)

def readF (w z o t d T y x : Tm) : Fm :=
  E fun F => validF w z o t d T F ∧ₘ pack x y ∊ₘ F

def validSep : Formula := params fun w z o t d T =>
  A fun s => separate s (validF w z o t d T)

def domainSep : Formula := params fun w z o t d T =>
  A fun s => separate s fun y => E fun x => readF w z o t d T y x

def rawReplacement : Formula := params fun w z o t d T =>
  replaceBy (readF w z o t d T)

def bitSep : Formula := params fun w z _ _ _ T =>
  A fun x => separate w fun n => Pool.cell T z x n

def negSep : Formula := params fun w _ o _ d T =>
  A fun v => separate w fun n => Eb w fun a => Eb w fun b =>
    Pool.cell T a b n ∧ₘ (a ≐ₘ o ∨ₘ (a ≐ₘ d ∧ₘ b ∊ₘ v))

def joinSep : Formula := params fun w _ _ t d T =>
  A fun g => A fun F => separate w fun n => Eb w fun a => Eb w fun b =>
    Pool.cell T a b n ∧ₘ (a ≐ₘ t ∨ₘ (a ≐ₘ d ∧ₘ
      Eb w fun i => Eb w fun k => E fun u => E fun v =>
        Pool.cell T i k b ∧ₘ pack i u ∊ₘ g ∧ₘ pack u v ∊ₘ F ∧ₘ k ∊ₘ v))

def extra : List Formula := [validSep, domainSep, rawReplacement, bitSep, negSep, joinSep]

end Raw

def rawSentences : List Formula := poolSentences ++ Raw.extra

theorem rawClosed (s : Formula) (hs : s ∈ rawSentences) : s.Scoped 0 := by
  rcases List.mem_append.mp hs with h | h
  · exact poolClosed s h
  · simp only [Raw.extra, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

namespace Raw

def Pairing (T : ZFSet.{0}) : Prop :=
  ∀ i j k, pair (pair (nat i) (nat j)) (nat k) ∈ T ↔ Nat.pair i j = k

def Bit (T x y : ZFSet.{0}) : Prop :=
  ∀ a ∈ ZFSet.omega, ∀ b ∈ ZFSet.omega, ∀ n ∈ ZFSet.omega,
    pair (pair a b) n ∈ T → (n ∈ y ↔ a = nat 0 ∧ b = x)

def Neg (T v y : ZFSet.{0}) : Prop :=
  ∀ a ∈ ZFSet.omega, ∀ b ∈ ZFSet.omega, ∀ n ∈ ZFSet.omega,
    pair (pair a b) n ∈ T → (n ∈ y ↔ a = nat 1 ∨ (a = nat 3 ∧ b ∈ v))

def Slice (T i v y : ZFSet.{0}) : Prop :=
  ∀ a ∈ ZFSet.omega, ∀ k ∈ ZFSet.omega, ∀ b ∈ ZFSet.omega, ∀ n ∈ ZFSet.omega,
    pair (pair i k) b ∈ T → pair (pair a b) n ∈ T →
      (n ∈ y ↔ a = nat 2 ∨ (a = nat 3 ∧ k ∈ v))

def Join (M T F g y : ZFSet.{0}) : Prop :=
  (∀ e ∈ g, ∃ i ∈ ZFSet.omega, ∃ u ∈ M, e = pair i u) ∧
  ∀ i ∈ ZFSet.omega, ∃ u ∈ M, ∃ v ∈ M,
    pair i u ∈ g ∧ (∀ r ∈ M, pair i r ∈ g → r = u) ∧
    pair u v ∈ F ∧ Slice T i v y

def Step (M T F x y : ZFSet.{0}) : Prop :=
  (x ∈ ZFSet.omega ∧ Bit T x y) ∨
  (∃ u ∈ M, ∃ v ∈ M, x = pair (nat 0) u ∧ pair u v ∈ F ∧ Neg T v y) ∨
  ∃ g ∈ M, x = pair (nat 1) g ∧ Join M T F g y

def Valid (M T F : ZFSet.{0}) : Prop :=
  ∀ e ∈ F, ∃ x ∈ M, ∃ y ∈ M, e = pair x y ∧ y ⊆ ZFSet.omega ∧ Step M T F x y

def Read (M T y x : ZFSet.{0}) : Prop :=
  ∃ F ∈ M, Valid M T F ∧ pair x y ∈ F

variable {M T F x y : ZFSet.{0}}

theorem entry (f : Valid M T F) (h : pair x y ∈ F) :
    x ∈ M ∧ y ∈ M ∧ y ⊆ ZFSet.omega ∧ Step M T F x y := by
  obtain ⟨a, ha, b, hb, e, hs, ht⟩ := f _ h
  obtain ⟨rfl, rfl⟩ := pair_inj.mp e
  exact ⟨ha, hb, hs, ht⟩

theorem desc_eq (hy : y ⊆ ZFSet.omega) (c : Code)
    (h : ∀ k, nat k ∈ y ↔ digit c k) : description c = y := by
  apply ZFSet.ext
  intro z
  by_cases hz : z ∈ ZFSet.omega
  · obtain ⟨k, rfl⟩ := Pool.omega_cases hz
    exact (mem_description c k).trans (h k).symm
  · exact ⟨fun e => (hz (subset_omega c e)).elim, fun e => (hz (hy e)).elim⟩

theorem right_lt (a b : ZFSet.{0}) : b.rank < (pair a b).rank := by
  have h : ({a, b} : ZFSet) ∈ pair a b := mem_pair.mpr (.inr rfl)
  exact (rank_lt_of_mem (show b ∈ ({a, b} : ZFSet) from mem_pair.mpr (.inr rfl))).trans
    (rank_lt_of_mem h)

theorem sound (ht : Pairing T) (f : Valid M T F) (he : pair x y ∈ F) :
    ∃ c : Code, c.raw = x ∧ description c = y := by
  induction x using (InvImage.wf ZFSet.rank wellFounded_lt).induction generalizing y with
  | h x ih =>
    obtain ⟨_, _, hy, s⟩ := entry f he
    rcases s with ⟨hx, h⟩ | ⟨u, _, v, _, rfl, hv, h⟩ | ⟨g, _, rfl, hg, h⟩
    · obtain ⟨n, rfl⟩ := Pool.omega_cases hx
      refine ⟨.bit n, rfl, desc_eq hy _ fun k => ?_⟩
      have e := h _ (nat_omega k.unpair.1) _ (nat_omega k.unpair.2) _ (nat_omega k)
        ((ht _ _ _).mpr (Nat.pair_unpair k))
      simpa only [digit, nat_injective.eq_iff] using e
    · obtain ⟨c, hc, rfl⟩ := ih u (right_lt _ _) hv
      refine ⟨.neg c, congrArg (pair (nat 0)) hc, desc_eq hy _ fun k => ?_⟩
      have e := h _ (nat_omega k.unpair.1) _ (nat_omega k.unpair.2) _ (nat_omega k)
        ((ht _ _ _).mpr (Nat.pair_unpair k))
      simpa only [digit, nat_injective.eq_iff, mem_description] using e
    · choose u hu v hv eu uniq ev sl using fun i => h _ (nat_omega i)
      have lt (i : ℕ) : (u i).rank < (pair (nat 1) g).rank :=
        (right_lt _ _).trans ((rank_lt_of_mem (eu i)).trans (right_lt _ _))
      choose c ec ed using fun i => ih (u i) (lt i) (ev i)
      have eg : graph (fun i => (c i).raw) = g := by
        apply ZFSet.ext
        intro e
        constructor
        · intro he'
          obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp he'
          simpa only [ec] using eu i
        · intro he'
          obtain ⟨j, hj, t, htm, rfl⟩ := hg _ he'
          obtain ⟨i, rfl⟩ := Pool.omega_cases hj
          exact (mem_graph _ i _).mpr ((ec i).trans (uniq i _ htm he').symm)
      refine ⟨.join c, congrArg (pair (nat 1)) eg, desc_eq hy _ fun k => ?_⟩
      have e := sl k.unpair.2.unpair.1 _ (nat_omega k.unpair.1)
        _ (nat_omega k.unpair.2.unpair.2) _ (nat_omega k.unpair.2) _ (nat_omega k)
        ((ht _ _ _).mpr (Nat.pair_unpair k.unpair.2))
        ((ht _ _ _).mpr (Nat.pair_unpair k))
      rw [← ed] at e
      simpa only [digit, nat_injective.eq_iff, mem_description] using e

theorem unique (ht : Pairing T) {u v : ZFSet.{0}}
    (hu : Read M T y u) (hv : Read M T y v) : u = v := by
  obtain ⟨F, _, hF, hf⟩ := hu
  obtain ⟨G, _, hG, hg⟩ := hv
  obtain ⟨c, ec, dc⟩ := sound ht hF hf
  obtain ⟨d, ed, dd⟩ := sound ht hG hg
  obtain rfl := description_injective (dc.trans dd.symm)
  exact ec.symm.trans ed

theorem step_mono {G : ZFSet.{0}} (s : Step M T F x y) (sub : F ⊆ G) : Step M T G x y := by
  rcases s with h | ⟨u, hu, v, hv, e, h, r⟩ | ⟨g, hg, e, h, r⟩
  · exact .inl h
  · exact .inr (.inl ⟨u, hu, v, hv, e, sub h, r⟩)
  · refine .inr (.inr ⟨g, hg, e, h, ?_⟩)
    intro i hi
    obtain ⟨u, hu, v, hv, eu, uniq, ev, he⟩ := r _ hi
    exact ⟨u, hu, v, hv, eu, uniq, sub ev, he⟩

variable (P : InternalForcing M) (hM : ModelsGround M)
    (h : ∀ s ∈ rawSentences, s.Realize M []) (hw : ZFSet.omega ∈ M) (hT : T ∈ M)

include P hM h in
theorem evaluate (s : Formula) (hs : s ∈ extra) : s.eval M [] := by
  have ha : s ∈ rawSentences := List.mem_append.mpr (.inr hs)
  exact (realize_iff P (hM.base P) _ (rawClosed s ha)).mp (h s ha)

def Saturated (M T D Y F : ZFSet.{0}) : Prop :=
  ∀ x ∈ D, ∀ y ∈ Y, y ⊆ ZFSet.omega → Step M T F x y → pair x y ∈ F

include P hM h hw hT in
theorem largest {D Y : ZFSet.{0}} (hD : D ∈ M) (hY : Y ∈ M) :
    ∃ F ∈ M, Valid M T F ∧ Saturated M T D Y F := by
  have B := hM.base P
  have A := groundBase P B
  have hn (i : ℕ) := P.down hw (nat_omega i)
  have sep : ∀ S ∈ M, DecisionFormula.Separate M S (Valid M T) :=
    evaluate P hM h validSep (.head _) _ hw _ (hn 0) _ (hn 1) _ (hn 2) _ (hn 3) _ hT
  obtain ⟨Q, hQ, pq⟩ := B.internal_power P (A.prod hD hY)
  obtain ⟨K, hK, spec⟩ := sep _ hQ
  let F := sUnion K
  have hF : F ∈ M := A.sUnion hK
  have sub (G : ZFSet.{0}) (hg : G ∈ K) : G ⊆ F := fun _ he => mem_sUnion.mpr ⟨G, hg, he⟩
  have valid : Valid M T F := by
    intro e he
    obtain ⟨G, hg, heG⟩ := mem_sUnion.mp he
    obtain ⟨x, hx, y, hy, eq, hs, st⟩ := ((spec G (P.down hK hg)).mp hg).2 _ heG
    exact ⟨x, hx, y, hy, eq, hs, step_mono st (sub G hg)⟩
  have bnd : F ⊆ prod D Y := by
    intro e he
    obtain ⟨G, hg, heG⟩ := mem_sUnion.mp he
    have hG := P.down hK hg
    exact ((pq G hG).mp ((spec G hG).mp hg).1) heG
  refine ⟨F, hF, valid, ?_⟩
  intro x hx y hy sy st
  let H := insert (pair x y) F
  have hxM := P.down hD hx
  have hyM := P.down hY hy
  have hH := Pool.insert_mem A (A.pair hxM hyM) hF
  have fsub : F ⊆ H := fun _ he => mem_insert_of_mem _ he
  have good : Valid M T H := by
    intro e he
    rcases mem_insert_iff.mp he with rfl | hf
    · exact ⟨x, hxM, y, hyM, rfl, sy, step_mono st fsub⟩
    obtain ⟨a, ha, b, hb, eq, ss, s⟩ := valid _ hf
    exact ⟨a, ha, b, hb, eq, ss, step_mono s fsub⟩
  have typed : H ⊆ prod D Y := by
    intro e he
    rcases mem_insert_iff.mp he with rfl | hf
    · exact pair_mem_prod.mpr ⟨hx, hy⟩
    · exact bnd hf
  exact sub H ((spec H hH).mpr ⟨(pq H hH).mpr typed, good⟩) (mem_insert _ _)

def NegEntry (T v n : ZFSet.{0}) : Prop :=
  ∃ a ∈ ZFSet.omega, ∃ b ∈ ZFSet.omega,
    pair (pair a b) n ∈ T ∧ (a = nat 1 ∨ (a = nat 3 ∧ b ∈ v))

def ChildEntry (M T g F b : ZFSet.{0}) : Prop :=
  ∃ i ∈ ZFSet.omega, ∃ k ∈ ZFSet.omega, ∃ u ∈ M, ∃ v ∈ M,
    pair (pair i k) b ∈ T ∧ pair i u ∈ g ∧ pair u v ∈ F ∧ k ∈ v

def JoinEntry (M T g F n : ZFSet.{0}) : Prop :=
  ∃ a ∈ ZFSet.omega, ∃ b ∈ ZFSet.omega,
    pair (pair a b) n ∈ T ∧ (a = nat 2 ∨ (a = nat 3 ∧ ChildEntry M T g F b))

theorem build (P : InternalForcing M) (hw : ZFSet.omega ∈ M)
    (c : Code) (p : ZFSet.{0} → Prop) (hs : DecisionFormula.Separate M ZFSet.omega p)
    (he : ∀ i, p (nat i) ↔ digit c i) : description c ∈ M := by
  obtain ⟨y, hy, spec⟩ := hs
  have hsub : y ⊆ ZFSet.omega := fun _ e => ((spec _ (P.down hy e)).mp e).1
  have hy' : description c = y := desc_eq hsub c fun i => by
    rw [spec _ (P.down hw (nat_omega i)), and_iff_right (nat_omega i), he]
  rwa [hy']

theorem lookup (ht : Pairing T) (k : ℕ) (p : ZFSet.{0} → ZFSet.{0} → Prop) :
    (∃ a ∈ ZFSet.omega, ∃ b ∈ ZFSet.omega, pair (pair a b) (nat k) ∈ T ∧ p a b) ↔
      p (nat k.unpair.1) (nat k.unpair.2) := by
  constructor
  · rintro ⟨a, ha, b, hb, e, h⟩
    obtain ⟨i, rfl⟩ := Pool.omega_cases ha
    obtain ⟨j, rfl⟩ := Pool.omega_cases hb
    obtain rfl := (ht i j k).mp e
    rwa [Nat.unpair_pair]
  · exact fun h => ⟨_, nat_omega _, _, nat_omega _, (ht _ _ _).mpr (Nat.pair_unpair k), h⟩

theorem child_entry {s : ℕ → Code} (ht : Pairing T) (f : Valid M T F)
    (hs : ∀ i, pair (s i).raw (description (s i)) ∈ F) (b : ℕ) :
    ChildEntry M T (graph fun i => (s i).raw) F (nat b) ↔
      digit (s b.unpair.1) b.unpair.2 := by
  constructor
  · rintro ⟨i, hi, k, hk, u, _, v, _, h1, h2, h3, h4⟩
    obtain ⟨j, rfl⟩ := Pool.omega_cases hi
    obtain ⟨n, rfl⟩ := Pool.omega_cases hk
    obtain rfl := (ht j n b).mp h1
    obtain rfl := (mem_graph _ j u).mp h2
    obtain ⟨c, hc, rfl⟩ := sound ht f h3
    obtain rfl := Code.raw_injective hc
    rw [Nat.unpair_pair]
    exact (mem_description _ _).mp h4
  · intro h
    have e := hs b.unpair.1
    obtain ⟨hu, hv, _⟩ := entry f e
    exact ⟨_, nat_omega _, _, nat_omega _, _, hu, _, hv,
      (ht _ _ _).mpr (Nat.pair_unpair b), (mem_graph _ _ _).mpr rfl,
      e, (mem_description _ _).mpr h⟩

variable (ht : Pairing T)

include P hM h hw hT ht

theorem bit_mem (n : ℕ) : description (.bit n) ∈ M := by
  have hn (i : ℕ) := P.down hw (nat_omega i)
  have sep : DecisionFormula.Separate M ZFSet.omega
      (fun k => pair (pair (nat 0) (nat n)) k ∈ T) :=
    evaluate P hM h bitSep (by simp [extra]) _ hw _ (hn 0) _ (hn 1) _ (hn 2)
      _ (hn 3) _ hT _ (hn n)
  refine build P hw _ _ sep ?_
  intro k
  rw [ht, digit]
  constructor
  · rintro rfl
    simp
  · rintro ⟨e, e'⟩
    exact Nat.pair_eq_of_unpair_eq (Prod.ext e e')

theorem neg_mem (c : Code) (hc : description c ∈ M) : description (.neg c) ∈ M := by
  have hn (i : ℕ) := P.down hw (nat_omega i)
  have sep : DecisionFormula.Separate M ZFSet.omega (NegEntry T (description c)) :=
    evaluate P hM h negSep (by simp [extra]) _ hw _ (hn 0) _ (hn 1) _ (hn 2)
      _ (hn 3) _ hT _ hc
  refine build P hw _ _ sep ?_
  intro k
  rw [NegEntry, lookup ht k (fun a b => a = nat 1 ∨ (a = nat 3 ∧ b ∈ description c))]
  simp only [digit, nat_injective.eq_iff, mem_description]

theorem join_mem (s : ℕ → Code) (hg : graph (fun i => (s i).raw) ∈ M)
    (hF : F ∈ M) (f : Valid M T F) (hs : ∀ i, pair (s i).raw (description (s i)) ∈ F) :
    description (.join s) ∈ M := by
  have hn (i : ℕ) := P.down hw (nat_omega i)
  have sep : DecisionFormula.Separate M ZFSet.omega
      (JoinEntry M T (graph fun i => (s i).raw) F) :=
    evaluate P hM h joinSep (by simp [extra]) _ hw _ (hn 0) _ (hn 1) _ (hn 2)
      _ (hn 3) _ hT _ hg _ hF
  refine build P hw _ _ sep ?_
  intro k
  rw [JoinEntry, lookup ht k (fun a b => a = nat 2 ∨
    (a = nat 3 ∧ ChildEntry M T (graph fun i => (s i).raw) F b))]
  simp only [digit, nat_injective.eq_iff, child_entry ht f hs]

omit P hM h hw hT in
theorem bit_step (n : ℕ) : Bit T (nat n) (description (.bit n)) := by
  intro a ha b hb k hk e
  obtain ⟨i, rfl⟩ := Pool.omega_cases ha
  obtain ⟨j, rfl⟩ := Pool.omega_cases hb
  obtain ⟨l, rfl⟩ := Pool.omega_cases hk
  obtain rfl := (ht i j l).mp e
  simp only [mem_description, digit, Nat.unpair_pair, nat_injective.eq_iff]

omit P hM h hw hT in
theorem neg_step (c : Code) : Neg T (description c) (description (.neg c)) := by
  intro a ha b hb k hk e
  obtain ⟨i, rfl⟩ := Pool.omega_cases ha
  obtain ⟨j, rfl⟩ := Pool.omega_cases hb
  obtain ⟨l, rfl⟩ := Pool.omega_cases hk
  obtain rfl := (ht i j l).mp e
  simp only [mem_description, digit, Nat.unpair_pair, nat_injective.eq_iff]

omit P hM h hw hT in
theorem join_step (s : ℕ → Code) (f : Valid M T F)
    (hs : ∀ i, pair (s i).raw (description (s i)) ∈ F) :
    Join M T F (graph fun i => (s i).raw) (description (.join s)) := by
  constructor
  · intro e he
    obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp he
    exact ⟨_, nat_omega i, _, (entry f (hs i)).1, rfl⟩
  intro i hi
  obtain ⟨m, rfl⟩ := Pool.omega_cases hi
  have h0 := entry f (hs m)
  refine ⟨_, h0.1, _, h0.2.1, (mem_graph _ m _).mpr rfl,
    fun r _ he => ((mem_graph _ m r).mp he).symm, hs m, ?_⟩
  intro a ha k hk b hb n hn e e'
  obtain ⟨r, rfl⟩ := Pool.omega_cases ha
  obtain ⟨l, rfl⟩ := Pool.omega_cases hk
  obtain ⟨j, rfl⟩ := Pool.omega_cases hb
  obtain ⟨u, rfl⟩ := Pool.omega_cases hn
  obtain rfl := (ht m l j).mp e
  obtain rfl := (ht _ _ u).mp e'
  simp only [mem_description, digit, Nat.unpair_pair, nat_injective.eq_iff]

theorem in_largest {D Y : ZFSet.{0}} (hD : D ∈ M) (tr : ∀ b ∈ D, ∀ a ∈ b, a ∈ D)
    (pow : ∀ y ∈ M, y ∈ Y ↔ y ⊆ ZFSet.omega)
    (hF : F ∈ M) (f : Valid M T F) (sat : Saturated M T D Y F)
    (c : Code) (hc : c.raw ∈ D) : pair c.raw (description c) ∈ F := by
  have right {u v : ZFSet.{0}} (e : pair u v ∈ D) : v ∈ D := by
    have hd : ({u, v} : ZFSet) ∈ D := tr _ e _ (mem_pair.mpr (.inr rfl))
    exact tr _ hd _ (mem_pair.mpr (.inr rfl))
  have add (a : Code) (ha : a.raw ∈ D) (hy : description a ∈ M)
      (st : Step M T F a.raw (description a)) : pair a.raw (description a) ∈ F :=
    sat _ ha _ ((pow _ hy).mpr (subset_omega a)) (subset_omega a) st
  induction c with
  | bit n =>
    exact add _ hc (bit_mem P hM h hw hT ht n) (.inl ⟨nat_omega n, bit_step ht n⟩)
  | neg c ih =>
    have hu : c.raw ∈ D := right (u := nat 0) hc
    have he := ih hu
    have hv := (entry f he).2.1
    exact add _ hc (neg_mem P hM h hw hT ht c hv)
      (.inr (.inl ⟨_, P.down hD hu, _, hv, rfl, he, neg_step ht c⟩))
  | join s ih =>
    have hg : graph (fun i => (s i).raw) ∈ D := right (u := nat 1) hc
    have hs (i : ℕ) : pair (s i).raw (description (s i)) ∈ F :=
      ih i (right (u := nat i) (tr _ hg _ ((mem_graph _ i _).mpr rfl)))
    exact add _ hc (join_mem P hM h hw hT ht s (P.down hD hg) hF f hs)
      (.inr (.inr ⟨_, P.down hD hg, rfl, join_step ht s f hs⟩))

theorem raw_using :
    ∃ D ∈ M, ∀ z, z ∈ D ↔ z ∈ M ∧ ∃ c : Code, c.raw = z := by
  obtain ⟨Y, hY, pow⟩ := BaseFragment.internal_power P (hM.base P) hw
  have hn (i : ℕ) := P.down hw (nat_omega i)
  have S : DecisionFormula.Separate M Y (fun y => ∃ x ∈ M, Read M T y x) :=
    evaluate P hM h domainSep (by simp [extra]) _ hw _ (hn 0) _ (hn 1) _ (hn 2)
      _ (hn 3) _ hT _ hY
  obtain ⟨A, hA, spec⟩ := S
  have R : CheckFormula.Replace M (Read M T) :=
    evaluate P hM h rawReplacement (by simp [extra]) _ hw _ (hn 0) _ (hn 1) _ (hn 2)
      _ (hn 3) _ hT
  obtain ⟨D, hD, hd⟩ := R _ hA (by
    intro y hy
    obtain ⟨x, hx, r⟩ := ((spec y (P.down hA hy)).mp hy).2
    exact ⟨x, hx, r, fun z _ rz => unique ht rz r⟩)
  refine ⟨D, hD, fun z => ?_⟩
  constructor
  · intro hz
    have hzM := P.down hD hz
    obtain ⟨y, _, F, _, f, he⟩ := (hd z hzM).mp hz
    obtain ⟨c, hc, _⟩ := sound ht f he
    exact ⟨hzM, c, hc⟩
  · rintro ⟨hz, c, rfl⟩
    obtain ⟨E, hE, hc, tr⟩ := transitiveCover P (hM.checkFragment P) hz
    obtain ⟨F, hF, f, sat⟩ := largest P hM h hw hT hE hY
    have he := in_largest P hM h hw hT ht hE tr pow hF f sat c hc
    have hy := (entry f he).2.1
    have read : Read M T (description c) c.raw := ⟨F, hF, f, he⟩
    have ha := (spec _ hy).mpr ⟨(pow _ hy).mpr (subset_omega c), _, hz, read⟩
    exact (hd _ hz).mpr ⟨_, ha, read⟩

end Raw

theorem raw_of_sentences {M : ZFSet.{0}} (P : InternalForcing M) (hM : ModelsGround M)
    (h : ∀ s ∈ rawSentences, s.Realize M []) (hw : ZFSet.omega ∈ M) :
    ∃ D ∈ M, ∀ z, z ∈ D ↔ z ∈ M ∧ ∃ c : Code, c.raw = z := by
  have hp : ∀ s ∈ poolSentences, s.Realize M [] :=
    fun s hs => h s (List.mem_append.mpr (.inl hs))
  obtain ⟨T, hT, ht⟩ := pairTable P hM hp hw
  exact Raw.raw_using P hM h hw hT ht

end IU1082.Conventional
