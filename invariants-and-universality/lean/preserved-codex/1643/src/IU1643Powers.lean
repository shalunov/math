import IU1643Realization

namespace InvariantsUniversality.FixedMoving.Iteration
open Cardinal Order InvariantsUniversality.MissingColors
noncomputable section
open scoped Classical

open FOL
abbrev L (n : ℕ) := Label (ℵ_ (n : Ordinal.{0}))
abbrev H (n : ℕ) := Label (max (succ ℵ₁) (succ #(L n)))
abbrev Vector (D : Book) (n : ℕ) := {f : L n → P → ℕ → Prop // Total D f}
abbrev Collapse (D : Book) (n : ℕ) := {f : L n → P → L (n+1) → Prop // Total D f}

local instance (n : ℕ) : Nonempty (L n) := mk_ne_zero_iff.mp (by
  rw [label_card]; exact (aleph_pos _).ne')

theorem infiniteL (n : ℕ) : ℵ₀ ≤ #(L n) := (aleph0_le_aleph _).trans_eq (label_card _).symm
theorem jump (n : ℕ) : #(L n) < #(L (n+1)) := by
  rw [label_card,label_card]
  exact aleph_lt_aleph.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self _))

theorem smallH (n : ℕ) : #(H n) < ℵ_ (Ordinal.omega0 : Ordinal.{0}) := by
  have lim := isSingular_aleph_omega0.{0}.isSuccLimit
  rw [label_card,label_card]
  exact max_lt (lim.succ_lt (aleph_lt_aleph.mpr Ordinal.one_lt_omega0))
    (lim.succ_lt (aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 n)))

theorem constant (D : Book) {X Y : Type} (y : Y) : Total D (fun (_ : X) (_ : P) z => z = y) :=
  ⟨fun p _ => ⟨p,y,refl ..,rfl⟩, fun _ _ _ _ a b => a.trans b.symm,fun _ _ _ _ h _ => h⟩

local instance (D : Book) (n : ℕ) : Nonempty (Vector D n) := ⟨⟨_,constant D 0⟩⟩
local instance (D : Book) (n : ℕ) : Nonempty (Collapse D n) :=
  ⟨⟨_,constant D (Classical.arbitrary _)⟩⟩

variable {D : Book} {n : ℕ} {M : Set V} {G : Set P}

def normalForm (f : Vector D n) : L n → Line := (nice_function f.property).choose
def decisions (f : Vector D n) (x : L n) : Set P :=
  {p | ∃ y q, (q,y) ∈ (normalForm f x).val ∧ Ext D ⊤ p q}
def miss (f : Collapse D n) := (preserves f.property (infiniteL n) (jump n)).choose

def nameIndex (g : GCH) (n : ℕ) : (L n → Line) ↪ H n :=
  ((Cardinal.le_def ..).mp ((power_bound g _ (infiniteL n)).trans_eq
    (label_card _).symm)).some

local instance (n : ℕ) : Nonempty (L n → Line) := ⟨fun _ => ⟨∅,Set.countable_empty⟩⟩
def indexOf (g : GCH) (f : Vector D n) := nameIndex g n (normalForm f)

def ones (D : Book) (l : Line) : Set P :=
  {p | ∃ q, (q,1) ∈ l.val ∧ Ext D ⊤ p q}

/-- A single set in the ground model codes the enumeration for each n.
Lookup returns a set of conditions forcing membership. -/
def catalog (D : Book) (g : GCH) (n : ℕ) : V :=
  graph (encode (H n)) (fun j => graph (encode (L n))
    (fun x => codes (ones D (Function.invFun (nameIndex g n) j x))))

def lookup (C : V) (j : H n) (x : L n) : V :=
  valAt (valAt C (encode _ j)) (encode _ x)

theorem lookup_index (g : GCH) (f : Vector D n) (x : L n) :
    lookup (catalog D g n) (indexOf g f) x = codes (ones D (normalForm f x)) := by
  unfold lookup catalog indexOf
  rw [read_graph (encode _).injective,read_graph (encode _).injective,
    Function.leftInverse_invFun (nameIndex g n).injective]

theorem membership (g : GCH) (h : Ground D M G) (f : Vector D n) (x : L n)
    (e : codes (decisions f x) ∈ M) :
    (∃ p ∈ G, f.val x p 1) ↔ ∃ p ∈ G, encode P p ∈ lookup (catalog D g n) (indexOf g f) x := by
  rw [lookup_index]
  have ok := (nice_function f.property).choose_spec
  have sub (p q : P) (y : ℕ) (a : (q,y) ∈ (normalForm f x).val) (b : Ext D ⊤ p q) :=
    f.property.2.2 _ _ _ _ (ok.2 x q y a) b
  constructor
  · rintro ⟨s,hs,w⟩
    obtain ⟨p,hp,y,q,a,b⟩ := h.meets e (by
      intro t
      obtain ⟨p,y,hp,z⟩ := ok.1 x t
      exact ⟨p,hp,y,z⟩)
    obtain ⟨r,_,u,v⟩ := h.generic.directed _ hp _ hs
    have eq := f.property.2.1 x r _ _ (f.property.2.2 _ _ _ _ (sub _ _ _ a b) u)
        (f.property.2.2 _ _ _ _ w v)
    subst y
    exact ⟨p,hp,(mem_codes ..).mpr ⟨q,a,b⟩⟩
  · rintro ⟨p,hp,w⟩
    obtain ⟨q,a,b⟩ := (mem_codes ..).mp w
    exact ⟨p,hp,sub _ _ _ a b⟩

def powerRule (D : Book) (g : GCH) (l : List V) : Set V :=
  ⋃ n : ℕ,
    let f := decode (Vector D n) (l.getD 0 ∅)
    let c := decode (Collapse D n) (l.getD 0 ∅)
    let x := decode (L n) (l.getD 1 ∅)
    {catalog D g n,encode _ (indexOf g f),codes (decisions f x),encode _ (miss c)}

theorem small_powerRule (D : Book) (g : GCH) : FiniteArity (powerRule D g) :=
  fun _ => Set.countable_iUnion (fun _ =>
    (((Set.countable_singleton _).insert _).insert _).insert _)

def PowerTrace (D : Book) (M : Set V) (G : Set P) :=
  ∀ n : ℕ, (∀ f ∈ Trace M (Collapse D n), ∃ y ∈ Trace M (L (n+1)),
    ∀ x ∈ Trace M (L n), ∀ p ∈ G, ¬ f.val x p y) ∧
    ∃ C ∈ M, ∀ f ∈ Trace M (Vector D n), ∃ j ∈ Trace M (H n), ∀ x ∈ Trace M (L n),
      (∃ p ∈ G, f.val x p 1) ↔ ∃ p ∈ G, encode P p ∈ lookup C j x

theorem trace_powers (g : GCH) (h : Ground D M G) (cl : ClosedUnder M (powerRule D g)) :
    PowerTrace D M G := by
  intro n
  have step (l) (hl : elem M l) := Set.iUnion_subset_iff.mp (cl l hl) n
  constructor
  · intro c hc
    change encode _ c ∈ M at hc
    have u := step [encode _ c] (by simp [elem,hc])
    simp only [List.getD_cons_zero,decode_encode] at u
    exact ⟨miss c,u (Or.inr (Or.inr (Or.inr rfl))),fun x _ p _ =>
      (preserves c.property (infiniteL n) (jump n)).choose_spec x p⟩
  refine ⟨catalog D g n,step [] (by simp [elem]) (Or.inl rfl),?_⟩
  intro f hf
  change encode _ f ∈ M at hf
  have t := step [encode _ f] (by simp [elem,hf])
  simp only [List.getD_cons_zero,decode_encode] at t
  refine ⟨indexOf g f,t (Or.inr (Or.inl rfl)),?_⟩
  intro x hx
  change encode _ x ∈ M at hx
  have u := step [encode _ f,encode _ x] (by simp [elem,hf,hx])
  simp only [List.getD_cons_succ,List.getD_cons_zero,decode_encode] at u
  exact membership g h f x (u (Or.inr (Or.inr (Or.inl rfl))))

end
end InvariantsUniversality.FixedMoving.Iteration
