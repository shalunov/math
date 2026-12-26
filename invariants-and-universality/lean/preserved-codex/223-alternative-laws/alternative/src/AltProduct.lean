import AltMatch

/-! Joint products on the model's own events. The only elementary rectangles
used in the calculation specify finitely many finite raw bit strings.
The passage to arbitrary internal events uses open covers of raw vectors. -/
open IU823
open IU1082 (real nat)
open ZFSet (pair)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.JPCube (fairHaar)
open scoped Classical ENNReal
noncomputable section
namespace IU223.Alt

set_option maxHeartbeats 200000
set_option maxRecDepth 1000
variable {M : U} {Z : TransitiveZF M} {α : Type*} {A : Box Z α}
variable {I J : Type} {L : ListIndex Z I} {K : ListIndex Z J}


def drawRaw (w : Raw K) (x : R M) (j : J) := w.get j x

def independent (w : Raw K) : Raw K where
  get j x := w.get j (fresh K j x)
  graph := w.code (j:=Prod.fst) (x:=fun t => fresh K t.1 t.2)
    (V.fst K.box (Re Z)) (fresh_coded K)

def rate (w : Raw K) (p : (J → R M) → Prop) := mass (fun x => p (drawRaw w x))
def Test (K : ListIndex Z J) (p : (J → R M) → Prop) :=
  ∀ w : Raw K, D (Re Z) (fun x => p (drawRaw w x))

def cell (s : Finset J) (k t : J → ℕ) (z : J → R M) :=
  ∀ j ∈ s, prefixId (z j).val (k j) = t j

def basic (c : (J → R M) → Prop) :=
  (∀ z, ¬ c z) ∨ ∃ s k t, ∀ z, c z ↔ cell s k t z

/-- A countable disjoint decomposition of an open set into raw cylinders.
Coverage only ranges over vectors in the model. -/
structure OpenCover (K : ListIndex Z J) (p : (J → R M) → Prop) where
  cells : ℕ → (J → R M) → Prop
  shape : ∀ n, basic (cells n)
  coded : ∀ w : Raw K, Pred (N Z) (fun n x => cells n (drawRaw w x))
  unique : ∀ n m z, cells n z → cells m z → n = m
  covers : ∀ w : Raw K, ∀ x, p (drawRaw w x) → ∃ n, cells n (drawRaw w x)

def OpenCover.union {p : (J → R M) → Prop} (c : OpenCover K p) (z : J → R M) :=
  ∃ n, c.cells n z

/-- The first two inputs are elementary sampler facts. The last is outer
regularity of a *single* raw pushforward, without any independence or
comparison assumptions on it. -/
structure ProductInput (Z : TransitiveZF M) : Prop where
  rows : ∀ i p, D (Re Z) p → mass (fun x => p (row Z i x)) = mass p
  rectangles : ∀ {J : Type} {K : ListIndex Z J} (f : Raw K) (s : Finset J) (k t : J → ℕ),
    rate (independent f) (cell s k t) =
      ∏ j ∈ s, mass (fun x => prefixId (f.get j x).val (k j) = t j)
  regular : ∀ {J : Type} {K : ListIndex Z J} (w : Raw K) (p : (J → R M) → Prop), Test K p →
    rate w p = ⨅ c : OpenCover K p, rate w c.union

variable {f g : Raw K}

theorem pad_rates (P : ProductInput Z) (f : Raw K) : EqualRaw (pad f) f :=
  fun j p dp => P.rows 0 (fun z => p (f.get j z)) (vtest (f:=f.get j) (f.slice j) dp)

theorem single_coupling (T : Splitting Z) (B : BorelAccuracy Z) (P : ProductInput Z)
    (e : Margins f g) :
    ∃ l r : Raw K, EqualRaw l f ∧ EqualRaw r g ∧
      ∀ j x, deg M (l.get j x).val = deg M (r.get j x).val := by
  have h : Margins (pad f) (pad g) := by
    intro j p d i
    exact (pad_rates P f j p d).trans ((e j p d i).trans (pad_rates P g j p d).symm)
  obtain ⟨s⟩ := run T f g
  exact ⟨pad f,mate s,pad_rates P f,fun j p d =>
    (matched T B s h j p d).trans (pad_rates P g j p d),fun j x => (mate_deg s j x).symm⟩

theorem basic_eq (P : ProductInput Z) (e : EqualRaw f g)
    {c : (J → R M) → Prop} (h : basic c) :
    rate (independent f) c = rate (independent g) c := by
  rcases h with h|⟨s,k,t,h⟩
  · exact mass_ext fun _ => iff_of_false (h _) (h _)
  · rw [show c = cell s k t from funext fun z => propext (h z),P.rectangles,P.rectangles]
    refine Finset.prod_congr rfl ?_
    intro j _
    exact e j (fun x => prefixId x.val (k j) = t j)
      ((prefix_num (x:=id) (V.self (Re Z)) (Num.const _)).eq (Num.const _))

theorem open_rate (T : Splitting Z) (w : Raw K) {p : (J → R M) → Prop} (c : OpenCover K p) :
    rate w c.union = ∑' n, rate w (c.cells n) :=
  T.series (c.coded w) (fun i j x => c.unique i j (drawRaw w x))

theorem projection (T : Splitting Z) (P : ProductInput Z) (e : EqualRaw f g)
    (p : (J → R M) → Prop) (dp : Test K p) :
    rate (independent f) p = rate (independent g) p := by
  rw [P.regular _ p dp,P.regular (independent g) p dp]
  apply iInf_congr
  intro c
  rw [open_rate T,open_rate T]
  exact tsum_congr fun n => basic_eq P e (c.shape n)

/-- One coded fair sample on the whole family. Each projection has the
specified raw product law on every model test, even for infinite lists. -/
theorem joint_coupling (T : Splitting Z) (B : BorelAccuracy Z) (P : ProductInput Z)
    (e : Margins f g) :
    ∃ l r : Raw K,
      (∀ p, Test K p → rate l p = rate (independent f) p) ∧
      (∀ p, Test K p → rate r p = rate (independent g) p) ∧
      ∀ x j, deg M (l.get j x).val = deg M (r.get j x).val := by
  obtain ⟨l,r,hl,hr,h⟩ := single_coupling T B P e
  exact ⟨independent l,independent r,projection T P hl,projection T P hr,
    fun x j => h j (fresh K j x)⟩

theorem invariant_products (T : Splitting Z) (B : BorelAccuracy Z) (P : ProductInput Z)
    (e : Margins f g) (p : (J → R M) → Prop) (dp : Test K p)
    (inv : ∀ u v : J → R M, (∀ j, deg M (u j).val = deg M (v j).val) → (p u ↔ p v)) :
    rate (independent f) p = rate (independent g) p := by
  obtain ⟨l,r,hl,hr,h⟩ := joint_coupling T B P e
  exact (hl p dp).symm.trans ((mass_ext fun x => inv _ _ (h x)).trans (hr p dp))

def quotient (K : ListIndex Z J) (b : U) (z : J → R M) :=
  vec K (fun j => deg M (z j).val) ∈ b

theorem quotient_test {b : U} (hb : b ∈ M) : Test K (quotient K b) := by
  intro w
  have v := w.graph.comp (B:=(Re Z).prod K.box) (r:=Prod.swap)
    ((V.snd (Re Z) K.box).pairing (V.fst _ _))
  exact (vvec K (b:=fun x j => deg M (w.get j x).val)
    (V.degree (x:=fun a : R M × J => w.get a.2 a.1) v) (fun x j => ⟨w.get j x,rfl⟩)).mem (V.const hb)

theorem arbitrary_representatives (T : Splitting Z) (B : BorelAccuracy Z) (P : ProductInput Z)
    {a : Base L} {F : Family L K} (hf : Valid a F f) (hg : Valid a F g) (b : U) (hb : b ∈ M) :
    mass (fun x => vec K (fun j => deg M (f.get j (fresh K j x)).val) ∈ b) =
    mass (fun x => vec K (fun j => deg M (g.get j (fresh K j x)).val) ∈ b) := by
  apply invariant_products T B P (valid_margins hf hg) (quotient K b) (quotient_test hb)
  exact fun _ _ h => iff_of_eq (congrArg (fun z => vec K z ∈ b) (funext h))

end IU223.Alt
