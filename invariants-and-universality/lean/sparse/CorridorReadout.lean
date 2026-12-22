module

public import DoubleIsometry

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root
variable {V W : Type u}

/-- Given an incoming edge at an ambient degree-two vertex, the other
neighbor is unique. The host can have any cardinality or degree elsewhere. -/
theorem degreeTwo_next_unique (H : SimpleGraph W) {p v x y : W}
    (hdeg : valency H v = 2) (hp : H.Adj p v)
    (hx : H.Adj v x) (hy : H.Adj v y) (hxp : x ≠ p) (hyp : y ≠ p) : x = y := by
  have htwo := (Cardinal.mk_eq_two_iff' (⟨p,hp.symm⟩ : H.neighborSet v)).mp hdeg
  exact congrArg Subtype.val (htwo.unique
    (fun h : (⟨x,hx⟩ : H.neighborSet v) = ⟨p,hp.symm⟩ =>
      hxp (congrArg Subtype.val h))
    (fun h : (⟨y,hy⟩ : H.neighborSet v) = ⟨p,hp.symm⟩ =>
      hyp (congrArg Subtype.val h)))

/-- Follow n steps after arriving at the second vertex of an ordered edge.
Every continuing vertex has ambient valency two and the next step is not a
backtrack. No requirement on terminal valency, global girth, or connectedness. -/
inductive Through (H : SimpleGraph W) : ℕ → W → W → W → Prop
  | stop (p v : W) : Through H 0 p v v
  | step {n : ℕ} {p v w y : W}
      (hdeg : valency H v = 2) (hp : H.Adj p v) (hv : H.Adj v w)
      (hne : w ≠ p) (rest : Through H n v w y) : Through H (n+1) p v y

theorem Through.endpoint_unique {H : SimpleGraph W} {n : ℕ} {p v x y : W}
    (h : Through H n p v x) (h' : Through H n p v y) : x = y := by
  induction h generalizing y with
  | stop _ _ => cases h'; rfl
  | @step n p v w x hd hp hv hne rest ih =>
    cases h' with
    | @step _ _ _ w' _ hd' hp' hv' hne' rest' =>
      have e := degreeTwo_next_unique H hd hp hv hv' hne hne'
      subst w'
      exact ih rest'

theorem Through.map {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    (hf : PreservesValency G H f) {n : ℕ} {p v y : V}
    (h : Through G n p v y) : Through H n (f p) (f v) (f y) := by
  induction h with
  | stop p v => exact .stop _ _
  | step hd hp hv hne _ ih =>
    exact .step ((hf _).symm.trans hd) (f.toHom.map_adj hp) (f.toHom.map_adj hv)
      (f.injective.ne hne) ih

/-- Possible endpoints after precisely n+1 edges from x. -/
def CorridorEnds (H : SimpleGraph W) (n : ℕ) (x : W) :=
  {y : W // ∃ v : H.neighborSet x, Through H n x v.val y}

/-- Each first edge reads at most one final endpoint, so there is no finite
multiplicity loss. This also holds for finite starting degree. -/
theorem mk_corridorEnds_le (H : SimpleGraph W) (n : ℕ) (x : W) :
    Cardinal.mk (CorridorEnds H n x) ≤ valency H x := by
  classical
  exact Cardinal.mk_le_of_injective
    (f := fun y : CorridorEnds H n x => y.property.choose) (by
      intro y z he
      apply Subtype.ext
      have hy := y.2.choose_spec
      have hz := z.2.choose_spec
      change y.2.choose = z.2.choose at he
      rw [← he] at hz
      exact Through.endpoint_unique hy hz)

/-- An end-certificate maps under embeddings preserving exact ambient valency. -/
def mappedCorridor {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    (hf : PreservesValency G H f) {n : ℕ} {x y : V}
    (hy : ∃ a : G.neighborSet x, Through G n x a.val y) :
    CorridorEnds H n (f x) :=
  ⟨f y, by
    obtain ⟨a,ha⟩ := hy
    exact ⟨⟨f a.1, f.toHom.map_adj a.2⟩, ha.map f hf⟩⟩

def CorridorRootFib (H : SimpleGraph W) (n : ℕ) (r : W) (b : Cardinal.{u}) :=
  {a : CorridorEnds H n r // valency H a.val = b}

abbrev CorridorRootVertex (H : SimpleGraph W) (n : ℕ) (r : W) (b : Cardinal.{u}) :=
  Σ a : CorridorRootFib H n r b, CorridorEnds H n a.val.val

/-- Tagged union over all degree-b candidate hubs, using the single root probe. -/
theorem mk_corridorRootVertex_le (H : SimpleGraph W) (n : ℕ) (r : W) (b : Cardinal.{u})
    (hb : ℵ₀ ≤ b) (hr : valency H r ≤ b) :
    Cardinal.mk (CorridorRootVertex H n r b) ≤ b := by
  have ha : Cardinal.mk (CorridorRootFib H n r b) ≤ b :=
    (Cardinal.mk_subtype_le _).trans ((mk_corridorEnds_le H n r).trans hr)
  rw [Cardinal.mk_sigma]
  calc
    _ ≤ Cardinal.sum (fun _ : CorridorRootFib H n r b => b) :=
      Cardinal.sum_le_sum _ _ fun a => (mk_corridorEnds_le H n a.val.val).trans a.property.le
    _ = Cardinal.mk (CorridorRootFib H n r b) * b := Cardinal.sum_const' _ _
    _ ≤ b * b := mul_le_mul' ha le_rfl
    _ = b := Cardinal.mul_eq_self hb

/-- Adjacency is read by exact ambient distance n+1, not by the presence
of a chosen walk in that host. This distinction is essential. -/
noncomputable def corridorRootDecode (H : SimpleGraph W) (n : ℕ) (r : W) (b : Cardinal.{u}) :
    SimpleGraph (CorridorRootVertex H n r b) where
  Adj a d := a.1 = d.1 ∧ H.edist a.2.val d.2.val = ↑(n + 1)
  symm.symm := by
    intro a d h
    exact ⟨h.1.symm, SimpleGraph.edist_comm.trans h.2⟩
  loopless := ⟨by
    intro p h
    have he : (0 : ℕ∞) = ↑(n + 1) := by simpa using h.2
    exact Nat.succ_ne_zero n (by exact_mod_cast he.symm)⟩

/-- Minimal interface needed on a graph with its edges replaced by equally
long corridors. Deliberately does not assume a special representation of
the subdivision or that any ambient host is a subdivision. -/
structure CorridorRealization (G : SimpleGraph V) (T : SimpleGraph W) (n : ℕ) where
  old : V ↪ W
  valency_old : ∀ x, valency T (old x) = valency G x
  edge_trace : ∀ ⦃x y⦄, G.Adj x y →
    ∃ a : T.neighborSet (old x), Through T n (old x) a.val (old y)
  edist_iff : ∀ x y, T.edist (old x) (old y) = ↑(n + 1) ↔ G.Adj x y

/-- Solver-independent arbitrary-host lower decoder. A single host root
decodes the entire coordinate, irrespective of unmarked host structure. -/
noncomputable def intoCorridorRootDecode {U Z : Type u} (A : SimpleGraph U)
    {G : SimpleGraph V} {T : SimpleGraph W} {n : ℕ}
    (S : CorridorRealization G T n) (k : A ↪g G) (H : SimpleGraph Z)
    (f : T ↪g H) (hv : PreservesValency T H f) (hi : PreservesEDist T H f)
    (r a : V) (b : Cardinal.{u}) (hra : G.Adj r a) (ha : valency G a = b)
    (hax : ∀ x, G.Adj a (k x)) : A ↪g corridorRootDecode H n (f (S.old r)) b where
  toFun x := ⟨⟨mappedCorridor f hv (S.edge_trace hra),
      (hv (S.old a)).symm.trans ((S.valency_old a).trans ha)⟩,
    mappedCorridor f hv (S.edge_trace (hax x))⟩
  inj' := by
    intro x y h
    exact k.injective (S.old.injective (f.injective (congrArg (fun p => p.2.val) h)))
  map_rel_iff' := by
    intro x y
    let z : CorridorRootFib H n (f (S.old r)) b := ⟨mappedCorridor f hv (S.edge_trace hra),
      (hv (S.old a)).symm.trans ((S.valency_old a).trans ha)⟩
    change (z = z ∧ H.edist (f (S.old (k x))) (f (S.old (k y))) = ↑(n + 1)) ↔ A.Adj x y
    rw [hi, S.edist_iff, k.map_adj_iff]
    simp

/-- One actual root controls every original coordinate with one decoder,
including for singular b and unbounded host degrees off the probes. -/
theorem simultaneousCorridorReadout {I Z : Type u} {A : I → Type u}
    (G : ∀ i, SimpleGraph (A i)) {B : SimpleGraph V} {T : SimpleGraph W} {n : ℕ}
    (S : CorridorRealization B T n)
    (H : SimpleGraph Z) (f : T ↪g H) (hv : PreservesValency T H f)
    (hi : PreservesEDist T H f) (b : I → Cardinal.{u})
    (r : V) (a : I → V) (liftGuest : ∀ i, G i ↪g B)
    (hb : ∀ i, ℵ₀ ≤ b i) (hr : ∀ i, valency B r ≤ b i)
    (ha : ∀ i, valency B (a i) = b i) (hra : ∀ i, B.Adj r (a i))
    (hax : ∀ i x, B.Adj (a i) (liftGuest i x)) :
    ∀ i, Cardinal.mk (CorridorRootVertex H n (f (S.old r)) (b i)) ≤ b i ∧
      Nonempty (G i ↪g corridorRootDecode H n (f (S.old r)) (b i)) := by
  intro i
  exact ⟨mk_corridorRootVertex_le H n (f (S.old r)) (b i) (hb i)
    ((hv (S.old r)).symm.trans_le ((S.valency_old r).trans_le (hr i))),
    ⟨intoCorridorRootDecode (G i) S (liftGuest i) H f hv hi r (a i) (b i)
      (hra i) (ha i) (hax i)⟩⟩

#print axioms degreeTwo_next_unique
#print axioms Through.endpoint_unique
#print axioms mk_corridorEnds_le
#print axioms intoCorridorRootDecode
#print axioms simultaneousCorridorReadout

end IU.Root
