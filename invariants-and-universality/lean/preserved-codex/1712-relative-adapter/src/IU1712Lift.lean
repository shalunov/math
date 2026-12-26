import IU1712ReadMap
/-! Reflection of a coded map. Collect all potential violations of its
coordinate inequalities into ONE explicitly defined dense set. Genuine
genericity applies if its code belongs to the supplied ground. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2200000
noncomputable section
universe u
namespace IU1712.Code
open IUActualGroundForcing MixedBV.Ground ZFSet
open Cardinal Order EastonGround EastonBV SparseSpectrum MixedBV
open scoped Classical
variable {P : Type u} [Preorder P] {S : Stage P} {G : Set S.forcing.Conditions}
  {r v : Cardinal.{u}} {m : Arrow} {l : Levels r}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage r
local notation "Mtx" => BooleanSimpleGraph B V
local notation "L" => ord r.ord
local notation "tag" => atOrd r.ord
local notation "N" => extension S.forcing G

variable (hG : Generic S.forcing G)

def decisions (R : B → B → Prop) : Set P := {p |
  (∀ a b, R a b → condition p ⊓ a ≤ b) ∨ ∃ a b, R a b ∧ condition p ≤ a ⊓ bᶜ}

theorem decision_dense (R : B → B → Prop) (p : P) : ∃ q ≤ p, q ∈ decisions R := by
  by_cases e : ∃ q ≤ p, ∃ a b, R a b ∧ condition q ≤ a ⊓ bᶜ
  · obtain ⟨q,h,t⟩ := e
    exact ⟨q,h,.inr t⟩
  refine ⟨p,le_rfl,.inl ?_⟩
  intro a b k
  apply disjoint_compl_right_iff.mp
  rw [disjoint_iff,inf_assoc,← disjoint_iff,← le_compl_iff_disjoint_right]
  apply (condition_le_iff _ _).mpr
  exact (lower_mem_hnot _ _).mpr fun q h t => e ⟨q,h,a,b,k,(condition_le_iff _ _).mpr t⟩

theorem decide_all {R : B → B → Prop} (h : S.groundSet (decisions R) ∈ S.M)
    (ok : ∀ a b, R a b → (S.generic hG).point.sees a → (S.generic hG).point.sees b) :
    ∃ q, S.iso q ∈ G ∧ ∀ a b, R a b → condition q ⊓ a ≤ b := by
  obtain ⟨q,hq,t|⟨a,b,k,f⟩⟩ := Stage.meets hG _ h (decision_dense R)
  · exact ⟨q,hq,t⟩
  · have p : (S.generic hG).point.sees (a ⊓ bᶜ) := ⟨q,hq,f⟩
    have pb := ok _ _ k ((S.generic hG).point.up inf_le_left p)
    exact ((S.generic hG).point.proper ((S.generic hG).point.up inf_compl_eq_bot.le ((S.generic hG).point.meet pb ((S.generic hG).point.up inf_le_right p)))).elim

/-- The ground set in the previous lemma contains no reference to the
filter. Its input consists of arrays of Boolean coefficients. -/
inductive Rule (l : Levels r) (m : Arrow) (A H : Mtx) (f : V → V → B)
    (g : V → V → V → V → B) : B → B → Prop where
  | total (x : V) : Rule l m A H f g ⊤ (⨆ y, f x y)
  | unique (x i j : V) (ne : i ≠ j) : Rule l m A H f g (f x i ⊓ f x j) ⊥
  | inj (x z i : V) (ne : x ≠ z) : Rule l m A H f g (f x i ⊓ f z i) ⊥
  | forth (x z i j : V) : Rule l m A H f g (f x i ⊓ f z j ⊓ A.bit x z) (H.bit i j)
  | reflect (x z i j : V) : Rule l m A H f g (f x i ⊓ f z j ⊓ H.bit i j) (A.bit x z)
  | cover (v : (mode l m).val) (x i y : V) :
      Rule l m A H f g (f x i ⊓ H.bit i y) (⨆ z, g x i y z ⊓ A.bit x z)
  | mono (v : (mode l m).val) (x i y z t : V) (ne : y ≠ z) :
      Rule l m A H f g (f x i ⊓ g x i y t ⊓ g x i z t) ⊥
  | single (v : (mode l m).val) (x i y z t : V) (ne : z ≠ t) :
      Rule l m A H f g (f x i ⊓ g x i y z ⊓ g x i y t) ⊥
  | forward (iso : (mode l m).iso) (x z i j : V) (n : ℕ) :
      Rule l m A H f g (f x i ⊓ f z j ⊓ Wood.nearBy A.bit n x z) (Wood.nearBy H.bit n i j)
  | backward (iso : (mode l m).iso) (x z i j : V) (n : ℕ) :
      Rule l m A H f g (f x i ⊓ f z j ⊓ Wood.nearBy H.bit n i j) (Wood.nearBy A.bit n x z)

variable {A H : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage r)}
  {f : DeltaCount.Stage r → DeltaCount.Stage r → PosetRO P}
  {g : DeltaCount.Stage r → DeltaCount.Stage r → DeltaCount.Stage r → DeltaCount.Stage r → PosetRO P}
  {D T E : ZFSet.{u}}

theorem send_of_rules {a : B} (ok : ∀ b c, Rule l m A H f g b c → a ⊓ b ≤ c) :
    (mode l m).sends a A H f := by
  refine ⟨fun x => by simpa only [inf_top_eq] using ok _ _ (.total x),?_,?_,?_,?_,?_⟩
  · intro x i j ne
    rw [inf_assoc]
    exact bot_unique (ok _ _ (.unique x i j ne))
  · intro x z i ne
    rw [inf_assoc]
    exact bot_unique (ok _ _ (.inj x z i ne))
  · intro x z i j
    refine le_antisymm (le_inf inf_le_left ?_) (le_inf inf_le_left ?_)
    · rw [inf_assoc a,inf_assoc a]
      exact ok _ _ (.forth x z i j)
    · rw [inf_assoc a,inf_assoc a]
      exact ok _ _ (.reflect x z i j)
  · intro v x i
    refine ⟨g x i,fun y => ?_,fun y z t ne => ?_,fun y z t ne => ?_⟩
    · rw [inf_assoc]
      exact ok _ _ (.cover v x i y)
    · rw [inf_assoc a,inf_assoc a]
      exact bot_unique (ok _ _ (.mono v x i y z t ne))
    · rw [inf_assoc a,inf_assoc a]
      exact bot_unique (ok _ _ (.single v x i y z t ne))
  · intro iso x z i j n
    dsimp only
    refine le_antisymm (le_inf inf_le_left ?_) (le_inf inf_le_left ?_)
    · rw [inf_assoc a,inf_assoc a]
      exact ok _ _ (.forward iso x z i j n)
    · rw [inf_assoc a,inf_assoc a]
      exact ok _ _ (.backward iso x z i j n)


/-- Collect reverse relations only for pairs for which one exists.
The collection is a single internal set of pairs of pairs. -/
def Table (U K D T C : ZFSet.{u}) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, Back U K D x K T y →
    ∃ R ∈ U, Match U R ∧
      (∀ w ∈ K, ZFSet.pair y w ∈ T → ∃ z ∈ K, ZFSet.pair x z ∈ D ∧ ZFSet.pair w z ∈ R) ∧
      ∀ w ∈ K, ∀ z ∈ K, ZFSet.pair w z ∈ R ↔ ZFSet.pair (ZFSet.pair x y) (ZFSet.pair w z) ∈ C

def Collect (U K : ZFSet.{u}) : Prop :=
  ∀ D ∈ U, ∀ T ∈ U, ∃ C ∈ U, Table U K D T C

def squareRows (e : Name B) (x y w z : V) : B :=
  let t (i : V) : Name B := Name.check (ordLabel r.ord i)
  Name.mem (Name.pair (Name.pair (t x) (t y)) (Name.pair (t w) (t z))) e

theorem squareTrace (hM : ModelsGround S.M) (hl : L ∈ S.M) {C : ZFSet.{u}} {c : Name B}
    (hc : Stage.Represents hG c C) (x i y z : V) :
    ZFSet.pair (ZFSet.pair (tag x) (tag i)) (ZFSet.pair (tag y) (tag z)) ∈ C ↔
      (S.generic hG).point.sees (squareRows c x i y z) := by
  have point (j : V) := Stage.rep_check hM hG (ordLabel r.ord j) (S.down hl (listed _ j))
  exact Stage.edge_iff hM hG (Stage.rep_pair hM hG (point x) (point i))
    (Stage.rep_pair hM hG (point y) (point z)) hc

theorem rules_hold (B₀ : FiniteFrame N) (hl : L ∈ N)
    (da : Shape L D) (th : Shape L T) (d : Trace hG r A.bit D) (t : Trace hG r H.bit T)
    (ee : Trace hG r f E) (map : MapTest m N omega L D L T E)
    (paths : (mode l m).iso → Paths S A ∧ Paths S H)
    {C : ZFSet.{u}} (tc : Table N L D T C)
    (gc : ∀ x i y z, ZFSet.pair (ZFSet.pair (tag x) (tag i)) (ZFSet.pair (tag y) (tag z)) ∈ C ↔
      (S.generic hG).point.sees (g x i y z)) :
    ∀ a b, Rule l m A H f g a b → (S.generic hG).point.sees a → (S.generic hG).point.sees b := by
  let W := (S.generic hG).point
  have here (x : V) := B₀.down hl (listed _ x)
  have one {x i z j : V} (u : W.sees (f x i)) (v : W.sees (f z j)) :
      (tag x = tag z ↔ tag i = tag j) :=
    map.1 _ (here x) _ (here i) _ (here z) _ (here j) ((ee _ _).mpr u) ((ee _ _).mpr v)
  have val (hv : (mode l m).val) (x i : V) (u : W.sees (f x i)) : Back N L D (tag x) L T (tag i) := by
    have p := (map.2.2 _ (listed _ x) _ (listed _ i) ((ee _ _).mpr u)).1
    cases m
    · exact False.elim hv
    · exact p
    · exact p
  have rev (hv : (mode l m).val) (x i : V) (u : W.sees (f x i)) :=
    tc _ (listed _ x) _ (listed _ i) (val hv x i u)
  have linked (x z i j : V) (u : W.sees (f x i ⊓ f z j)) :=
    (map.2.2 _ (listed _ x) _ (listed _ i) ((ee _ _).mpr (W.up inf_le_left u))).2
      _ (listed _ z) _ (listed _ j) ((ee _ _).mpr (W.up inf_le_right u))
  have metric (iso : (mode l m).iso) (x z i j : V) (n : ℕ) (u : W.sees (f x i ⊓ f z j)) :
      W.sees (Wood.nearBy A.bit n x z) ↔ W.sees (Wood.nearBy H.bit n i j) := by
    rw [readPaths hG B₀ hl da d (paths iso).1,readPaths hG B₀ hl th t (paths iso).2,
      ← steps_iff B₀ (here z) (here x),← steps_iff B₀ (here j) (here i)]
    rw [inf_comm] at u
    have p := (linked z x j i u).2
    cases m
    · exact False.elim iso
    · exact False.elim iso
    · exact p _ (von_mem _)
  intro a b rule u
  cases rule with
  | total x =>
    obtain ⟨z,hz,e⟩ := map.2.1 _ (listed _ x)
    obtain ⟨i,rfl⟩ := (Stage.ordinal_elements _ _).mp hz
    exact W.up (le_iSup _ i) ((ee x i).mp e)
  | unique x i j ne =>
    exact (ne (listed_inj _ ((one (W.up inf_le_left u) (W.up inf_le_right u)).mp rfl))).elim
  | inj x z i ne =>
    exact (ne (listed_inj _ ((one (W.up inf_le_left u) (W.up inf_le_right u)).mpr rfl))).elim
  | forth x z i j =>
    exact (t _ _).mp ((linked x z i j (W.up inf_le_left u)).1.mp ((d _ _).mpr (W.up inf_le_right u)))
  | reflect x z i j =>
    exact (d _ _).mp ((linked x z i j (W.up inf_le_left u)).1.mpr ((t _ _).mpr (W.up inf_le_right u)))
  | cover v x i y =>
    obtain ⟨R,_,_,k,c⟩ := rev v x i (W.up inf_le_left u)
    obtain ⟨z,hz,e,p⟩ := k _ (listed _ y) ((t _ _).mpr (W.up inf_le_right u))
    obtain ⟨j,rfl⟩ := (Stage.ordinal_elements _ _).mp hz
    have a := (gc x i y j).mp ((c _ (listed _ y) _ (listed _ j)).mp p)
    exact W.up (le_iSup (fun w => g x i y w ⊓ A.bit x w) j) (W.meet a ((d _ _).mp e))
  | mono v x i y z w ne =>
    obtain ⟨R,_,h,_,c⟩ := rev v x i (W.up (inf_le_left.trans inf_le_left) u)
    have a := (c _ (listed _ y) _ (listed _ w)).mpr ((gc _ _ _ _).mpr
      (W.up (inf_le_left.trans inf_le_right) u))
    have b := (c _ (listed _ z) _ (listed _ w)).mpr ((gc _ _ _ _).mpr (W.up inf_le_right u))
    exact (ne (listed_inj _ ((h _ (here y) _ (here w) _ (here z) _ (here w) a b).mpr rfl))).elim
  | single v x i y z w ne =>
    obtain ⟨R,_,h,_,c⟩ := rev v x i (W.up (inf_le_left.trans inf_le_left) u)
    have a := (c _ (listed _ y) _ (listed _ z)).mpr ((gc _ _ _ _).mpr
      (W.up (inf_le_left.trans inf_le_right) u))
    have b := (c _ (listed _ y) _ (listed _ w)).mpr ((gc _ _ _ _).mpr (W.up inf_le_right u))
    exact (ne (listed_inj _ ((h _ (here y) _ (here z) _ (here y) _ (here w) a b).mp rfl))).elim
  | forward iso x z i j n =>
    exact (metric iso x z i j n (W.up inf_le_left u)).mp (W.up inf_le_right u)
  | backward iso x z i j n =>
    exact (metric iso x z i j n (W.up inf_le_left u)).mpr (W.up inf_le_right u)


/-- No truth or graph conclusions. These are ground membership requirements
on the dense tests for two arrays and the original ground name codes. -/
def Supported (S : Stage P) (l : Levels r) (m : Arrow)
    (A H : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage r)) : Prop :=
  ((mode l m).iso → Paths S A ∧ Paths S H) ∧
  ∀ e ∈ S.M, ∀ c ∈ S.M,
    S.groundSet (decisions (Rule l m A H (rowsOf r (S.decode e))
      (squareRows (S.decode c)))) ∈ S.M

theorem liftMap (hM : ModelsGround S.M) (ho : omega ∈ N) (hl : L ∈ S.M)
    (collect : Collect N L) (hd : D ∈ N) (ht : T ∈ N) (he : E ∈ N)
    (da : Shape L D) (th : Shape L T) (d : Trace hG r A.bit D) (t : Trace hG r H.bit T)
    (map : MapTest m N omega L D L T E) (stock : Supported S l m A H)
    (p : P) (hp : S.iso p ∈ G) :
    ∃ q ≤ p, ∃ f, (mode l m).sends (condition q) A H f := by
  obtain ⟨C,hc,tab⟩ := collect _ hd _ ht
  obtain ⟨e,hem,hen,rfl⟩ := (mem_extension _ _ _).mp he
  obtain ⟨c,hcm,hcn,rfl⟩ := (mem_extension _ _ _).mp hc
  have rep (b : ZFSet.{u}) (hb : b ∈ S.M) (hn : HereditaryName S.forcing b) :
      Stage.Represents hG (S.decode b) (val S.forcing G b) := by
    refine ⟨b,hb,hn,?_,rfl⟩
    rw [Name.beq_refl]
    exact (S.generic hG).point.top
  have lN := ground_subset_extension S.forcing (hM.checkFragment S.forcing) hG hl
  obtain ⟨w,hw,ok⟩ := decide_all hG (stock.2 e hem c hcm)
    (rules_hold hG (finiteFrame hM hG ho) lN da th d t (traceName hG hM hl (rep e hem hen))
      map stock.1 tab (squareTrace hG hM hl (rep c hcm hcn)))
  obtain ⟨b,_,bp,bw⟩ := hG.directed hp hw
  obtain ⟨q,rfl⟩ := S.iso.surjective b
  exact ⟨q,(S.le _ _).mp bp,_,send_of_rules (g := squareRows (S.decode c)) fun a b k =>
    (inf_le_inf (condition_mono ((S.le _ _).mp bw)) le_rfl).trans (ok a b k)⟩

end IU1712.Code
end
