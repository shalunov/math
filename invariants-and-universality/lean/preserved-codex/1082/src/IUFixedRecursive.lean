import IUFixedPool
import IUSymmetry

/-!
# Arithmetic graphs relative to a ground real

These Separation instances concern just graphs on ω and the extraction of
a subset of ω. In the primitive-recursion clause a finite graph certifies
each successful computation. Minimal search checks that all previous
outputs exist and are nonzero, including when the tested function is partial.
-/

set_option autoImplicit false
noncomputable section

namespace IU1082.Conventional

open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open Pool

namespace Numeral

local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both
local infixr:30 " ∨ₘ " => either
local infixr:25 " ⟹ₘ " => implies

def graphF (w : Tm) (R : Tm → Tm → Fm) : Fm :=
  A fun s => separate s fun z =>
    Eb w fun i => Eb w fun j => z ≐ₘ pack i j ∧ₘ R i j

def historyF (w zero T F G a b c : Tm) : Fm :=
  E fun g => pack b c ∊ₘ g ∧ₘ
    Ab w fun j => Ab w fun y => pack j y ∊ₘ g ⟹ₘ
      (j ≐ₘ zero ∧ₘ pack a y ∊ₘ F) ∨ₘ
      Eb w fun i => Eb w fun x =>
        succF i j ∧ₘ pack i x ∊ₘ g ∧ₘ
        Eb w fun u => Eb w fun v =>
          cell T i x u ∧ₘ cell T a u v ∧ₘ pack v y ∊ₘ G

inductive Rule where
  | zero | succ | left | right | oracle | pair | comp | prec | search | read

def Rule.sentence : Rule → Formula
  | .zero => (A fun w => A fun z => graphF w fun _ y => y ≐ₘ z) 0
  | .succ => (A fun w => graphF w succF) 0
  | .left => (A fun w => A fun T => graphF w fun x y =>
      Eb w fun v => cell T y v x) 0
  | .right => (A fun w => A fun T => graphF w fun x y =>
      Eb w fun u => cell T u y x) 0
  | .oracle => (A fun w => A fun z => A fun o => A fun d =>
      graphF w fun x y => (x ∊ₘ d ∧ₘ y ≐ₘ o) ∨ₘ (negation (x ∊ₘ d) ∧ₘ y ≐ₘ z)) 0
  | .pair => (A fun w => A fun T => A fun F => A fun G => graphF w fun x y =>
      Eb w fun u => Eb w fun v => pack x u ∊ₘ F ∧ₘ pack x v ∊ₘ G ∧ₘ cell T u v y) 0
  | .comp => (A fun w => A fun F => A fun G => graphF w fun x y =>
      Eb w fun u => pack x u ∊ₘ G ∧ₘ pack u y ∊ₘ F) 0
  | .prec => (A fun w => A fun z => A fun T => A fun F => A fun G => graphF w fun x y =>
      Eb w fun a => Eb w fun b => cell T a b x ∧ₘ historyF w z T F G a b y) 0
  | .search => (A fun w => A fun z => A fun T => A fun F => graphF w fun x y =>
      (Eb w fun u => cell T x y u ∧ₘ pack u z ∊ₘ F) ∧ₘ
      Ab w fun j => j ∊ₘ y ⟹ₘ Eb w fun u => Eb w fun v =>
        cell T x j u ∧ₘ pack u v ∊ₘ F ∧ₘ negation (v ≐ₘ z)) 0
  | .read => (A fun F => A fun o => A fun s => separate s fun x => pack x o ∊ₘ F) 0

def rules : List Rule := [.zero, .succ, .left, .right, .oracle, .pair, .comp, .prec, .search, .read]

theorem ruleClosed (r : Rule) : r.sentence.Scoped 0 := by
  cases r <;> decide

end Numeral

open Numeral

def recursiveSentences : List Formula := poolSentences ++ rules.map Rule.sentence

theorem recursiveClosed (s : Formula) (hs : s ∈ recursiveSentences) : s.Scoped 0 := by
  rcases List.mem_append.mp hs with hp | hr
  · exact poolClosed s hp
  · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr
    exact ruleClosed r

namespace Numeral

variable {M : ZFSet.{0}}

theorem eval_rule (P : InternalForcing M) (hM : ModelsGround M)
    (h : ∀ s ∈ recursiveSentences, s.Realize M []) (r : Rule) :
    r.sentence.eval M [] := by
  have hr : r ∈ rules := by cases r <;> simp [rules]
  exact (realize_iff P (hM.base P) _ (ruleClosed r)).mp
    (h _ (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨r, hr, rfl⟩))))

def Sep (M w : ZFSet.{0}) (R : ZFSet.{0} → ZFSet.{0} → Prop) : Prop :=
  ∀ s ∈ M, ∃ r ∈ M, ∀ z ∈ M,
    z ∈ r ↔ z ∈ s ∧ ∃ i ∈ w, ∃ j ∈ w, z = pair i j ∧ R i j

def Correct (F : ZFSet.{0}) (f : ℕ →. ℕ) : Prop :=
  ∀ i j, pair (nat i) (nat j) ∈ F ↔ j ∈ f i

def HasGraph (M : ZFSet.{0}) (f : ℕ →. ℕ) : Prop :=
  ∃ F ∈ M, F ⊆ prod ZFSet.omega ZFSet.omega ∧ Correct F f

def Pairing (T : ZFSet.{0}) : Prop :=
  ∀ i j k, pair (pair (nat i) (nat j)) (nat k) ∈ T ↔ Nat.pair i j = k

theorem obtain_graph (P : InternalForcing M) (B : GroundBase M) (hw : ZFSet.omega ∈ M)
    {f : ℕ →. ℕ} {R : ZFSet.{0} → ZFSet.{0} → Prop}
    (hsep : Sep M ZFSet.omega R) (hc : ∀ i j, R (nat i) (nat j) ↔ j ∈ f i) :
    HasGraph M f := by
  have hs := B.prod hw hw
  obtain ⟨g, hg, H⟩ := hsep _ hs
  refine ⟨g, hg, fun z hz => ((H _ (P.down hg hz)).mp hz).1, fun i j => ?_⟩
  have hz := pair_mem_prod.mpr ⟨nat_omega i, nat_omega j⟩
  rw [H _ (P.down hs hz), ← hc]
  constructor
  · rintro ⟨_, a, _, b, _, he, hr⟩
    obtain ⟨rfl, rfl⟩ := pair_inj.mp he
    exact hr
  · exact fun hr => ⟨hz, _, nat_omega i, _, nat_omega j, rfl, hr⟩

def Step (w T G a i x y : ZFSet.{0}) : Prop :=
  ∃ u ∈ w, ∃ v ∈ w, pair (pair i x) u ∈ T ∧ pair (pair a u) v ∈ T ∧ pair v y ∈ G

def History (M w zero T F G a b c : ZFSet.{0}) : Prop :=
  ∃ g ∈ M, pair b c ∈ g ∧
    ∀ j ∈ w, ∀ y ∈ w, pair j y ∈ g →
      (j = zero ∧ pair a y ∈ F) ∨
      ∃ i ∈ w, ∃ x ∈ w, Succ i j ∧ pair i x ∈ g ∧ Step w T G a i x y

def Prim (M w z T F G x y : ZFSet.{0}) : Prop :=
  ∃ a ∈ w, ∃ b ∈ w, pair (pair a b) x ∈ T ∧ History M w z T F G a b y

def Search (w z T F x y : ZFSet.{0}) : Prop :=
  (∃ u ∈ w, pair (pair x y) u ∈ T ∧ pair u z ∈ F) ∧
  ∀ j ∈ w, j ∈ y → ∃ u ∈ w, ∃ v ∈ w,
    pair (pair x j) u ∈ T ∧ pair u v ∈ F ∧ v ≠ z

variable {T F G : ZFSet.{0}} {f g : ℕ →. ℕ}

theorem step_iff (ht : Pairing T) (hg : Correct G g) (a i x y : ℕ) :
    Step ZFSet.omega T G (nat a) (nat i) (nat x) (nat y) ↔
      y ∈ g (Nat.pair a (Nat.pair i x)) := by
  constructor
  · rintro ⟨u, hu, v, hv, h1, h2, h3⟩
    obtain ⟨m, rfl⟩ := omega_cases hu
    obtain ⟨n, rfl⟩ := omega_cases hv
    obtain rfl := (ht i x m).mp h1
    obtain rfl := (ht _ _ n).mp h2
    exact (hg _ _).mp h3
  · exact fun h => ⟨_, nat_omega (Nat.pair i x), _, nat_omega (Nat.pair a (Nat.pair i x)),
      (ht _ _ _).mpr rfl, (ht _ _ _).mpr rfl, (hg _ _).mpr h⟩

def iter (f g : ℕ →. ℕ) (a n : ℕ) : Part ℕ :=
  n.rec (f a) fun i prev => prev.bind fun x => g (Nat.pair a (Nat.pair i x))

theorem history_iff (B : GroundBase M) (hn : ∀ i, nat i ∈ M)
    (ht : Pairing T) (hf : Correct F f) (hg : Correct G g) (a n y : ℕ) :
    History M ZFSet.omega (nat 0) T F G (nat a) (nat n) (nat y) ↔
      y ∈ iter f g a n := by
  induction n generalizing y with
  | zero =>
    change _ ↔ y ∈ f a
    constructor
    · rintro ⟨H, _, he, hs⟩
      rcases hs _ (nat_omega 0) _ (nat_omega y) he with ⟨_, h⟩ | ⟨i, hi, _, _, h, _⟩
      · exact (hf _ _).mp h
      · obtain ⟨k, rfl⟩ := omega_cases hi
        exact (Nat.succ_ne_zero _ ((succ_iff k 0).mp h)).elim
    · intro hy
      refine ⟨_, B.singleton (B.pair (hn 0) (hn y)), mem_singleton.mpr rfl, ?_⟩
      intro j _ z _ he
      obtain ⟨rfl, rfl⟩ := pair_inj.mp (mem_singleton.mp he)
      exact .inl ⟨rfl, (hf a y).mpr hy⟩
  | succ n ih =>
    change _ ↔ y ∈ (iter f g a n).bind (fun x => g (Nat.pair a (Nat.pair n x)))
    rw [Part.mem_bind_iff]
    constructor
    · rintro ⟨H, hH, he, hs⟩
      rcases hs _ (nat_omega (n+1)) _ (nat_omega y) he with
        ⟨heq, _⟩ | ⟨i, hi, x, hx, h1, h2, h3⟩
      · exact (Nat.succ_ne_zero _ (nat_injective heq)).elim
      · obtain ⟨k, rfl⟩ := omega_cases hi
        obtain ⟨l, rfl⟩ := omega_cases hx
        have hk := Nat.succ.inj ((succ_iff k n.succ).mp h1)
        subst k
        exact ⟨l, (ih l).mp ⟨H, hH, h2, hs⟩, (step_iff ht hg a n l y).mp h3⟩
    · rintro ⟨x, hx, hy⟩
      obtain ⟨H, hH, he, hs⟩ := (ih x).mpr hx
      refine ⟨_, Pool.insert_mem B (B.pair (hn (n+1)) (hn y)) hH, mem_insert _ _, ?_⟩
      intro j hj z hz h
      rcases mem_insert_iff.mp h with h | h
      · obtain ⟨rfl, rfl⟩ := pair_inj.mp h
        exact .inr ⟨_, nat_omega n, _, nat_omega x, (succ_iff _ _).mpr rfl,
          mem_insert_of_mem _ he, (step_iff ht hg a n x y).mpr hy⟩
      · rcases hs _ hj _ hz h with h0 | ⟨i, hi, u, hu, h1, h2, h3⟩
        · exact .inl h0
        · exact .inr ⟨i, hi, u, hu, h1, mem_insert_of_mem _ h2, h3⟩

theorem prim_iff (B : GroundBase M) (hn : ∀ i, nat i ∈ M)
    (ht : Pairing T) (hf : Correct F f) (hg : Correct G g) (i y : ℕ) :
    Prim M ZFSet.omega (nat 0) T F G (nat i) (nat y) ↔
      y ∈ iter f g i.unpair.1 i.unpair.2 := by
  constructor
  · rintro ⟨a, ha, b, hb, hp, hh⟩
    obtain ⟨x, rfl⟩ := omega_cases ha
    obtain ⟨n, rfl⟩ := omega_cases hb
    obtain rfl := (ht x n i).mp hp
    rw [Nat.unpair_pair]
    exact (history_iff B hn ht hf hg x n y).mp hh
  · exact fun hh => ⟨_, nat_omega i.unpair.1, _, nat_omega i.unpair.2,
      (ht _ _ _).mpr (Nat.pair_unpair i), (history_iff B hn ht hf hg _ _ _).mpr hh⟩

theorem search_iff (ht : Pairing T) (hf : Correct F f) (i y : ℕ) :
    Search ZFSet.omega (nat 0) T F (nat i) (nat y) ↔
      y ∈ Nat.rfind (fun n => Part.map (fun v => decide (v = 0)) (f (Nat.pair i n))) := by
  have lt (m : ℕ) : nat m ∈ nat y ↔ m < y := by
    rw [nat, nat, Ordinal.toZFSet_mem_toZFSet_iff, Nat.cast_lt]
  refine Iff.trans ?_ (Nat.mem_rfind (n := y)
    (p := fun n => Part.map (fun v => decide (v = 0)) (f (Nat.pair i n)))).symm
  constructor
  · rintro ⟨⟨u, hu, he, hz⟩, prev⟩
    obtain ⟨k, rfl⟩ := omega_cases hu
    obtain rfl := (ht i y k).mp he
    refine ⟨(Part.mem_map_iff _).mpr ⟨0, (hf _ _).mp hz, rfl⟩, ?_⟩
    intro m hm
    obtain ⟨a, ha, b, hb, he, h, hn⟩ := prev _ (nat_omega m) ((lt m).mpr hm)
    obtain ⟨s, rfl⟩ := omega_cases ha
    obtain ⟨t, rfl⟩ := omega_cases hb
    obtain rfl := (ht i m s).mp he
    exact (Part.mem_map_iff _).mpr ⟨t, (hf _ _).mp h,
      decide_eq_false (fun e => hn (congrArg nat e))⟩
  · rintro ⟨h0, prev⟩
    obtain ⟨v, hv, he⟩ := (Part.mem_map_iff _).mp h0
    have hv0 : v = 0 := of_decide_eq_true he
    subst v
    refine ⟨⟨_, nat_omega (Nat.pair i y), (ht _ _ _).mpr rfl, (hf _ _).mpr hv⟩, ?_⟩
    intro j hj hjy
    obtain ⟨m, rfl⟩ := omega_cases hj
    obtain ⟨v, hv, he⟩ := (Part.mem_map_iff _).mp (prev ((lt m).mp hjy))
    have hne : v ≠ 0 := by intro hv0; subst v; contradiction
    exact ⟨_, nat_omega (Nat.pair i m), _, nat_omega v, (ht _ _ _).mpr rfl,
      (hf _ _).mpr hv, fun e => hne (nat_injective e)⟩

variable (P : InternalForcing M) (hM : ModelsGround M)
  (h : ∀ s ∈ recursiveSentences, s.Realize M []) (hw : ZFSet.omega ∈ M)

include P hM h hw

theorem oracle_graph (b : Cantor) (hb : real b ∈ M) : HasGraph M (physicalTapeOracle b) := by
  have hs : ∀ w ∈ M, ∀ z ∈ M, ∀ o ∈ M, ∀ d ∈ M,
      Sep M w (fun i j => (i ∈ d ∧ j = o) ∨ (i ∉ d ∧ j = z)) :=
    eval_rule P hM h .oracle
  refine obtain_graph P (groundBase P (hM.base P)) hw
    (hs _ hw _ (P.down hw (nat_omega 0)) _ (P.down hw (nat_omega 1)) _ hb) ?_
  intro i j
  simp only [mem_real, physicalTapeOracle, Part.mem_some_iff, nat_injective.eq_iff]
  cases b i <;> simp

theorem recursive_graph {O : Set (ℕ →. ℕ)} (ho : ∀ g ∈ O, HasGraph M g)
    {f : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) : HasGraph M f := by
  have B := groundBase P (hM.base P)
  have hn := fun i => P.down hw (nat_omega i)
  have hp : ∀ s ∈ poolSentences, s.Realize M [] :=
    fun s hs => h s (List.mem_append.mpr (.inl hs))
  obtain ⟨T, ht, et⟩ := pairTable P hM hp hw
  induction hf with
  | zero =>
    have hs : ∀ w ∈ M, ∀ z ∈ M, Sep M w (fun _ y => y = z) := eval_rule P hM h .zero
    refine obtain_graph P B hw (hs _ hw _ (hn 0)) ?_
    intro i j
    exact nat_injective.eq_iff.trans Part.mem_some_iff.symm
  | succ =>
    have hs : ∀ w ∈ M, Sep M w Succ := eval_rule P hM h .succ
    refine obtain_graph P B hw (hs _ hw) ?_
    intro i j
    exact (succ_iff i j).trans (eq_comm.trans Part.mem_some_iff.symm)
  | left =>
    have hs : ∀ w ∈ M, ∀ t ∈ M,
        Sep M w (fun x y => ∃ v ∈ w, pair (pair y v) x ∈ t) := eval_rule P hM h .left
    refine obtain_graph P B hw (hs _ hw _ ht) ?_
    intro i j
    change _ ↔ j ∈ Part.some i.unpair.1
    rw [Part.mem_some_iff]
    constructor
    · rintro ⟨v, hv, he⟩
      obtain ⟨k, rfl⟩ := omega_cases hv
      obtain rfl := (et j k i).mp he
      rw [Nat.unpair_pair]
    · rintro rfl
      exact ⟨_, nat_omega i.unpair.2, (et _ _ _).mpr (Nat.pair_unpair i)⟩
  | right =>
    have hs : ∀ w ∈ M, ∀ t ∈ M,
        Sep M w (fun x y => ∃ u ∈ w, pair (pair u y) x ∈ t) := eval_rule P hM h .right
    refine obtain_graph P B hw (hs _ hw _ ht) ?_
    intro i j
    change _ ↔ j ∈ Part.some i.unpair.2
    rw [Part.mem_some_iff]
    constructor
    · rintro ⟨u, hu, he⟩
      obtain ⟨k, rfl⟩ := omega_cases hu
      obtain rfl := (et k j i).mp he
      rw [Nat.unpair_pair]
    · rintro rfl
      exact ⟨_, nat_omega i.unpair.1, (et _ _ _).mpr (Nat.pair_unpair i)⟩
  | oracle g hg => exact ho g hg
  | @pair f g _ _ ihf ihg =>
    obtain ⟨F, hF, _, ef⟩ := ihf
    obtain ⟨G, hG, _, eg⟩ := ihg
    have hs : ∀ w ∈ M, ∀ t ∈ M, ∀ r ∈ M, ∀ s ∈ M,
        Sep M w (fun x y => ∃ u ∈ w, ∃ v ∈ w, pair x u ∈ r ∧ pair x v ∈ s ∧
          pair (pair u v) y ∈ t) := eval_rule P hM h .pair
    refine obtain_graph P B hw (hs _ hw _ ht _ hF _ hG) ?_
    intro i j
    change _ ↔ j ∈ (Part.map Nat.pair (f i)).bind (fun k => Part.map k (g i))
    simp only [Part.mem_bind_iff, Part.mem_map_iff]
    constructor
    · rintro ⟨u, hu, v, hv, h1, h2, h3⟩
      obtain ⟨a, rfl⟩ := omega_cases hu
      obtain ⟨b, rfl⟩ := omega_cases hv
      exact ⟨Nat.pair a, ⟨a, (ef _ _).mp h1, rfl⟩, b, (eg _ _).mp h2, (et _ _ _).mp h3⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, he⟩
      exact ⟨_, nat_omega a, _, nat_omega b, (ef _ _).mpr ha, (eg _ _).mpr hb,
        (et _ _ _).mpr he⟩
  | @comp f g _ _ ihf ihg =>
    obtain ⟨F, hF, _, ef⟩ := ihf
    obtain ⟨G, hG, _, eg⟩ := ihg
    have hs : ∀ w ∈ M, ∀ r ∈ M, ∀ s ∈ M,
        Sep M w (fun x y => ∃ u ∈ w, pair x u ∈ s ∧ pair u y ∈ r) :=
      eval_rule P hM h .comp
    refine obtain_graph P B hw (hs _ hw _ hF _ hG) ?_
    intro i j
    change _ ↔ j ∈ (g i).bind f
    refine Iff.trans ?_ (Part.mem_bind_iff (f := g i) (g := f) (b := j)).symm
    constructor
    · rintro ⟨u, hu, h1, h2⟩
      obtain ⟨a, rfl⟩ := omega_cases hu
      exact ⟨a, (eg _ _).mp h1, (ef _ _).mp h2⟩
    · exact fun ⟨a, h1, h2⟩ => ⟨_, nat_omega a, (eg _ _).mpr h1, (ef _ _).mpr h2⟩
  | @prec f g _ _ ihf ihg =>
    obtain ⟨F, hF, _, ef⟩ := ihf
    obtain ⟨G, hG, _, eg⟩ := ihg
    have hs : ∀ w ∈ M, ∀ z ∈ M, ∀ t ∈ M, ∀ r ∈ M, ∀ s ∈ M,
        Sep M w (Prim M w z t r s) := eval_rule P hM h .prec
    refine obtain_graph P B hw (hs _ hw _ (hn 0) _ ht _ hF _ hG) ?_
    intro i j
    exact prim_iff B hn et ef eg i j
  | rfind _ ih =>
    obtain ⟨F, hF, _, ef⟩ := ih
    have hs : ∀ w ∈ M, ∀ z ∈ M, ∀ t ∈ M, ∀ r ∈ M,
        Sep M w (Search w z t r) := eval_rule P hM h .search
    exact obtain_graph P B hw (hs _ hw _ (hn 0) _ ht _ hF) (search_iff et ef)

end Numeral

variable {M : ZFSet.{0}} (P : InternalForcing M) (hM : ModelsGround M)
  (h : ∀ s ∈ recursiveSentences, s.Realize M []) (hw : ZFSet.omega ∈ M)

include P hM h hw

theorem recursive_of_sentences :
    ∀ f : ℕ → ℕ, ActualTotalRecursiveIn ∅ f → graph (fun i => nat (f i)) ∈ M := by
  intro f hf
  obtain ⟨F, hF, ht, e⟩ := recursive_graph P hM h hw
    (O := ∅) (fun g hg => (Set.notMem_empty g hg).elim) hf
  suffices F = graph (fun i => nat (f i)) by rwa [← this]
  refine ZFSet.ext fun z => ?_
  constructor
  · intro hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp (ht hz)
    obtain ⟨i, rfl⟩ := omega_cases hx
    obtain ⟨j, rfl⟩ := omega_cases hy
    have he : j = f i := Part.mem_some_iff.mp ((e i j).mp hz)
    subst j
    exact ZFSet.mem_range.mpr ⟨i, rfl⟩
  · intro hz
    obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hz
    exact (e i (f i)).mpr (Part.mem_some_iff.mpr rfl)

theorem relative_of_sentences :
    ∀ b d : Cantor, real b ∈ M →
      ActualTotalRecursiveIn {physicalTapeOracle b} (fun i => (d i).toNat) → real d ∈ M := by
  intro b d hb hd
  have ho : ∀ g ∈ ({physicalTapeOracle b} : Set (ℕ →. ℕ)), HasGraph M g := by
    intro g hg
    obtain rfl := Set.mem_singleton_iff.mp hg
    exact oracle_graph P hM h hw b hb
  obtain ⟨F, hF, _, e⟩ := recursive_graph P hM h hw ho hd
  have hs : ∀ r ∈ M, ∀ o ∈ M, ∀ s ∈ M, ∃ t ∈ M, ∀ x ∈ M,
      x ∈ t ↔ x ∈ s ∧ pair x o ∈ r := eval_rule P hM h .read
  obtain ⟨t, ht, spec⟩ := hs _ hF _ (P.down hw (nat_omega 1)) _ hw
  have eq (i : ℕ) : pair (nat i) (nat 1) ∈ F ↔ d i = true := by
    rw [e i 1, Part.mem_some_iff]
    change 1 = (d i).toNat ↔ d i = true
    cases d i <;> simp
  suffices t = real d by rwa [← this]
  refine ZFSet.ext fun x => ?_
  constructor
  · intro hx
    obtain ⟨hx', h1⟩ := (spec x (P.down ht hx)).mp hx
    obtain ⟨i, rfl⟩ := omega_cases hx'
    exact (mem_real d i).mpr ((eq i).mp h1)
  · intro hx
    obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hx
    exact (spec _ (P.down hw (nat_omega i.val))).mpr
      ⟨nat_omega i.val, (eq i.val).mpr i.property⟩

end IU1082.Conventional
