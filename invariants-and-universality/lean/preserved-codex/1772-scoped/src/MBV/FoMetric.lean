import MBV.FoBank

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 400000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {ρ k : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "N" => Name B
namespace Wood
open scoped Classical
local notation "L" => ordLabel ρ.ord
variable {l : Levels ρ} {X Y E : Name (PosetRO P)} {c d : PosetRO P}

/-- A forest in the original capped class on the indicated context. -/
def ForestAt (l : Levels ρ) (X : N) (c : B) : Prop :=
  GraphAt L c X ∧ ∃ G : BooleanSimpleGraph B V, Capped l G ∧ Acyclic G c ∧
    ∀ x y, c ⊓ G.bit x y = c ⊓ mem (pair (check (L x)) (check (L y))) X

theorem ForestAt.cap (h : ForestAt l X c) : CapName l X c := by
  obtain ⟨g,G,cap,_,read⟩ := h
  exact ⟨g,G,cap,read⟩

theorem ForestAt.normal (h : ForestAt l X c) :
    ∃ G : BooleanSimpleGraph B V, Capped l G ∧ Acyclic G ⊤ ∧
      ∀ x y, G.bit x y = c ⊓ mem (pair (check (L x)) (check (L y))) X := by
  obtain ⟨G,hG,_,eq⟩ := h.cap.normalized
  obtain ⟨_,A,_,ac,read⟩ := h
  exact ⟨G,hG,acyclic_mask ac (fun x y => (eq x y).trans_le (read x y).ge),eq⟩

theorem ForestAt.shrink (h : ForestAt l X c) (lt : d ≤ c) : ForestAt l X d := by
  refine ⟨(h.cap.restrict lt).1,?_⟩
  obtain ⟨_,G,g,a,e⟩ := h
  exact ⟨G,g,acyclic_sub a lt (fun _ _ => inf_le_right),fun x y => Plain.subcontext lt (e x y)⟩

theorem read_forest {G : BooleanSimpleGraph B V} (cap : Capped l G) (a : Acyclic G ⊤) :
    ForestAt l (G.readGraph L) ⊤ := by
  refine ⟨(read_capped cap).1,G,cap,a,?_⟩
  intro x y
  rw [BooleanSimpleGraph.readGraph,ground_graphMatrix_read L (ordLabel_inj _)]

/-- The Boolean truth of distance at most n. All finite bounds fail
between disconnected components. -/
def nearBy {W : Type u} (R : W → W → B) : ℕ → W → W → B
  | 0, x, y => if x = y then ⊤ else ⊥
  | n+1, x, y => nearBy R n x y ⊔ ⨆ z, R x z ⊓ nearBy R n z y

def near (X : N) : ℕ → V → V → B :=
  nearBy (fun x z : V => mem (pair (check (L x)) (check (L z))) X)

theorem nearBy_congr {W : Type u} {R T : W → W → B}
    (eq : ∀ x y, c ⊓ R x y = c ⊓ T x y) (n : ℕ) (x y : W) :
    c ⊓ nearBy R n x y = c ⊓ nearBy T n x y := by
  induction n generalizing x y with
  | zero => rw [nearBy,nearBy]
  | succ n ih =>
    rw [nearBy,nearBy,inf_sup_left,inf_sup_left,ih,inf_iSup_eq,inf_iSup_eq]
    apply congrArg (fun a => c ⊓ nearBy T n x y ⊔ a)
    refine iSup_congr fun z => ?_
    rw [inf_inf_distrib_left c (R x z),inf_inf_distrib_left c (T x z),eq,ih z y]

/-- On the image pieces of E, preserve and reflect every distance bound
in the whole host, using the original exact valency convention. -/
def IsoAt (ρ : Cardinal.{u}) (c : B) (X Y E : N) : Prop :=
  ValEmbeddingAt (ordLabel ρ.ord) c X Y E ∧ ∀ x y v w n,
    let a := c ⊓ assignedPairRead (ordLabel ρ.ord) E x (check (ordLabel ρ.ord v)) ⊓
      assignedPairRead (ordLabel ρ.ord) E y (check (ordLabel ρ.ord w))
    a ⊓ near (ρ := ρ) X n x y = a ⊓ near (ρ := ρ) Y n v w

def Cover (l : Levels ρ) (J : Type u) (d : B) : Prop :=
  ∃ Y : J → N, (∀ j, ForestAt l (Y j) d) ∧
    ∀ c (X : N), ForestAt l X c → ∀ p : P, condition p ≤ d → condition p ≤ c →
      ∃ q ≤ p, ∃ j, ∃ E, IsoAt ρ (condition q) X (Y j) E

def number (l : Levels ρ) (d : B) : Cardinal.{u} :=
  sInf {k | ∃ J : Type u, #J = k ∧ Cover l J d}

theorem same_distances (eq : ∀ x y, c ⊓ mem (pair (check (L x)) (check (L y))) X =
    c ⊓ mem (pair (check (L x)) (check (L y))) Y) (n : ℕ) (x y : V) :
    c ⊓ near X n x y = c ⊓ near Y n x y :=
  nearBy_congr (R := fun x z : V => mem (pair (check (L x)) (check (L z))) X)
    (T := fun x z : V => mem (pair (check (L x)) (check (L z))) Y) eq n x y
#print axioms nearBy_congr
#print ForestAt
#print IsoAt
#print Cover
#print axioms ForestAt.normal
#print axioms ForestAt.shrink
#print axioms read_forest
#print axioms same_distances
end Wood
end MixedBV
end
