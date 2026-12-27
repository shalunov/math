import Index872
import Graphs872

/-!
Relative partial recursion in the set structure. The constructors are the
ones in Slices872, Nat.RecursiveIn, with a singleton oracle. Partial maps are
sets of ordered pairs. Their undefined values correspond to missing pairs.
The number pairing function is the square-shell pairing of Nat.pair.
-/
namespace IU872.ZF.Ops
universe u
variable {V : Type u} (M : Ops V)

/-- The trace has exactly b+1 entries. -/
def AddTrace (a b c : V) :=
  ∃ t, M.IsFun t (M.succ b) M.N ∧ M.App t M.zero a ∧ M.App t b c ∧
    ∀ i, M.E i b → ∀ j, M.App t i j → M.App t (M.succ i) (M.succ j)

def MulTrace (a b c : V) :=
  ∃ t, M.IsFun t (M.succ b) M.N ∧ M.App t M.zero M.zero ∧ M.App t b c ∧
    ∀ i, M.E i b → ∀ j, M.App t i j →
      ∃ k, M.App t (M.succ i) k ∧ M.AddTrace j a k

def SquarePair (a b c : V) :=
  (M.E a b ∧ ∃ d, M.MulTrace b b d ∧ M.AddTrace d a c) ∨
  (¬ M.E a b) ∧ ∃ d e, M.MulTrace a a d ∧ M.AddTrace d a e ∧ M.AddTrace e b c

def Partial (f : V) :=
  (∀ z, M.E z f → ∃ a b, M.E a M.N ∧ M.E b M.N ∧ z = M.op a b) ∧
  ∀ a b c, M.App f a b → M.App f a c → b = c

/-- Reading the pairing table. -/
def Enc (P a b c : V) := M.App P (M.op a b) c

def Initial (P f : V) :=
  (∀ i j, M.E i M.N → (M.App f i j ↔ j = M.zero)) ∨
  (∀ i j, M.E i M.N → (M.App f i j ↔ j = M.succ i)) ∨
  (∀ i j, M.E i M.N → (M.App f i j ↔ ∃ k, M.Enc P j k i)) ∨
  (∀ i j, M.E i M.N → (M.App f i j ↔ ∃ k, M.Enc P k j i))

/-- Value v of the n-th stage, requiring every preceding stage defined. -/
def PrimTrace (P g h a n v : V) :=
  ∃ t, M.IsFun t (M.succ n) M.N ∧ M.App t n v ∧
    (∃ u, M.App g a u ∧ M.App t M.zero u) ∧
    ∀ i, M.E i n → ∃ u j k w, M.App t i u ∧ M.Enc P i u j ∧
      M.Enc P a j k ∧ M.App h k w ∧ M.App t (M.succ i) w

def BinaryRule (P g h f : V) :=
  (∀ i v, M.App f i v ↔ ∃ j k, M.App g i j ∧ M.App h i k ∧ M.Enc P j k v) ∨
  (∀ i v, M.App f i v ↔ ∃ j, M.App h i j ∧ M.App g j v) ∨
  (∀ i v, M.App f i v ↔ ∃ a n, M.Enc P a n i ∧ M.PrimTrace P g h a n v)

/-- Minimization requires every earlier test to terminate with nonzero value. -/
def SearchRule (P g f : V) :=
  ∀ a n, M.App f a n ↔
    (∃ k, M.Enc P a n k ∧ M.App g k M.zero) ∧
    ∀ i, M.E i n → ∃ k w, M.Enc P a i k ∧ M.App g k w ∧ ¬ w = M.zero

def Generates (P C f : V) :=
  M.Initial P f ∨ (∃ g h, M.E g C ∧ M.E h C ∧ M.BinaryRule P g h f) ∨
    (∃ g, M.E g C ∧ M.SearchRule P g f)

def ClosedRec (P C : V) :=
  ∀ f, M.Partial f → M.Generates P C f → M.E f C

def RecursiveFrom (P x y : V) :=
  ∀ C, M.ClosedRec P C → M.E y C → M.E x C

variable {M}

set_option maxHeartbeats 2000000 in
theorem FO.squarePair : M.FO (fun t : V × V => ∃ a b,
    t.1 = M.op a b ∧ M.SquarePair a b t.2) := by
  unfold SquarePair MulTrace AddTrace
  zf_form

set_option maxHeartbeats 2000000 in
theorem FO.recursiveFrom (P : V) :
    M.FO (fun t : V × V => M.RecursiveFrom P t.1 t.2) := by
  unfold RecursiveFrom ClosedRec Generates Initial BinaryRule PrimTrace SearchRule Enc Partial
  zf_form

namespace Model
variable (h : M.Model) {x y z f g P C D : V}
include h

theorem pairing_graph :
    ∃ P, ∀ i j k, M.Enc P i j k ↔
      M.E i M.N ∧ M.E j M.N ∧ M.E k M.N ∧ M.SquarePair i j k := by
  obtain ⟨P,_,spec⟩ := h.graph (h.prod M.N M.N) M.N
    (fun t k => ∃ i j, t = M.op i j ∧ M.SquarePair i j k) FO.squarePair
  refine ⟨P,?_⟩
  intro i j k
  rw [Enc,spec,h.op_mem]
  constructor
  · rintro ⟨⟨hi,hj⟩,hk,u,v,e,d⟩
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
    exact ⟨hi,hj,hk,d⟩
  · rintro ⟨hi,hj,hk,d⟩
    exact ⟨⟨hi,hj⟩,hk,_,_,rfl,d⟩

noncomputable def pairTable (h : M.Model) : V := h.pairing_graph.choose

theorem pairTable_spec (i j k : V) :
    M.Enc h.pairTable i j k ↔ M.E i M.N ∧ M.E j M.N ∧ M.E k M.N ∧ M.SquarePair i j k :=
  h.pairing_graph.choose_spec _ _ _

/-- On tapes this is reducibility relative to one binary oracle, with the
input and output graphs used directly. -/
def TuringLe (x y : V) := M.RecursiveFrom h.pairTable x y

def SameDegree (x y : V) := h.TuringLe x y ∧ h.TuringLe y x

theorem turing_fo : M.FO (fun z : V × V => h.TuringLe z.1 z.2) :=
  FO.recursiveFrom h.pairTable

theorem same_degree_fo : M.FO (fun z : V × V => h.SameDegree z.1 z.2) :=
  .and h.turing_fo (FO.subst₂ (p := h.TuringLe) h.turing_fo .last (.prev .root))

theorem turing_refl (x : V) : h.TuringLe x x := fun _ _ hx => hx

theorem turing_trans (a : h.TuringLe x y) (b : h.TuringLe y z) :
    h.TuringLe x z := fun C hc hz => a C hc (b C hc hz)

theorem partial_tape (hx : M.E x h.tape) : M.Partial x := by
  have f := h.space_iff.mp (h.tape_sub _ hx)
  exact ⟨f.1,fun _ _ _ a b => h.app_unique f a b⟩

/-- The intersection of the internal closed classes containing the oracle
is itself an internal closed class of partial maps, and is least. -/
theorem recursive_class (hy : M.E y h.tape) :
    ∃ C, M.E y C ∧ M.ClosedRec h.pairTable C ∧
      (∀ f, M.E f C ↔ M.Partial f ∧ h.TuringLe f y) ∧
      ∀ D, M.ClosedRec h.pairTable D → M.E y D → M.Sub C D := by
  let p := fun f => M.Partial f ∧ h.TuringLe f y
  have dec : M.FO p := by
    apply FO.and
    · unfold Partial
      zf_form
    · exact FO.subst₂ (p := h.TuringLe) h.turing_fo .root .c
  obtain ⟨C,t⟩ := h.sep (M.pow (h.prod M.N M.N)) p dec
  have e (f) : M.E f C ↔ M.Partial f ∧ h.TuringLe f y := by
    constructor
    · exact fun hf => ((t _).mp hf).2
    · intro a
      exact (t _).mpr ⟨h.pow.mpr (fun z hz => h.prod_iff.mpr (a.1.1 _ hz)),a⟩
  have sub : ∀ D, M.ClosedRec h.pairTable D → M.E y D → M.Sub C D :=
    fun D hd yd f hf => ((e _).mp hf).2 D hd yd
  refine ⟨C,(e _).mpr ⟨h.partial_tape hy,h.turing_refl y⟩,?_,e,sub⟩
  intro f pf gen
  refine (e _).mpr ⟨pf,?_⟩
  intro D hd yd
  apply hd f pf
  rcases gen with a|⟨g,u,hg,hu,b⟩|⟨g,hg,b⟩
  · exact .inl a
  · exact .inr (.inl ⟨g,u,sub _ hd yd _ hg,sub _ hd yd _ hu,b⟩)
  · exact .inr (.inr ⟨g,sub _ hd yd _ hg,b⟩)

theorem degree_equivalence :
    ∃ r, M.EquivOn h.tape r ∧ ∀ x y, M.App r x y ↔
      M.E x h.tape ∧ M.E y h.tape ∧ h.SameDegree x y := by
  obtain ⟨r,_,er⟩ := h.graph h.tape h.tape h.SameDegree h.same_degree_fo
  refine ⟨r,⟨?_,?_,?_⟩,er⟩
  · intro x hx
    exact (er _ _).mpr ⟨hx,hx,h.turing_refl x,h.turing_refl x⟩
  · intro x y hx hy e
    obtain ⟨_,_,a,b⟩ := (er _ _).mp e
    exact (er _ _).mpr ⟨hy,hx,b,a⟩
  · intro x y z hx _ hz e e'
    obtain ⟨_,_,a,b⟩ := (er _ _).mp e
    obtain ⟨_,_,c,d⟩ := (er _ _).mp e'
    exact (er _ _).mpr ⟨hx,hz,h.turing_trans a c,h.turing_trans d b⟩

theorem turing_cover :
    ∃ D q, M.Cover q h.tape D ∧
      (∀ x d, M.App q x d ↔ M.E x h.tape ∧
        ∀ y, M.E y d ↔ M.E y h.tape ∧ h.SameDegree x y) ∧
      (∀ x y d e, M.App q x d → M.App q y e → (d = e ↔ h.SameDegree x y)) := by
  obtain ⟨r,hr,er⟩ := h.degree_equivalence
  obtain ⟨D,q,hq,eq,ker⟩ := quotient_cover h h.tape r hr
  refine ⟨D,q,hq,?_,?_⟩
  · intro x d
    rw [eq]
    constructor
    · rintro ⟨hx,hd⟩
      refine ⟨hx,fun y => (hd y).trans ?_⟩
      exact ⟨fun ⟨hy,e⟩ => ⟨hy,((er _ _).mp e).2.2⟩,
        fun ⟨hy,e⟩ => ⟨hy,(er _ _).mpr ⟨hx,hy,e⟩⟩⟩
    · rintro ⟨hx,hd⟩
      refine ⟨hx,fun y => (hd y).trans ?_⟩
      exact ⟨fun ⟨hy,e⟩ => ⟨hy,(er _ _).mpr ⟨hx,hy,e⟩⟩,
        fun ⟨hy,e⟩ => ⟨hy,((er _ _).mp e).2.2⟩⟩
  · intro x y d e xd ye
    rw [ker _ _ _ _ xd ye,er]
    exact ⟨fun a => a.2.2,fun a => ⟨((eq _ _).mp xd).1,((eq _ _).mp ye).1,a⟩⟩

end Model
end IU872.ZF.Ops
