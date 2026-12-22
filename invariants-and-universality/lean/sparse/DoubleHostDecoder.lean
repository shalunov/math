module

public import DoubleIsometry

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root
variable {V W : Type u}

/-- Candidate endpoints of a nonbacktracking two-edge walk through a degree-two vertex. -/
def TwoReach (H : SimpleGraph W) (x : W) :=
  {y : W // ∃ m, H.Adj x m ∧ valency H m = 2 ∧ H.Adj m y ∧ y ≠ x}

private def TwoMid (H : SimpleGraph W) (x : W) :=
  {m : H.neighborSet x // valency H m.1 = 2}

theorem mk_twoReach_le (H : SimpleGraph W) (x : W) {b : Cardinal.{u}}
    (hb : ℵ₀ ≤ b) (hx : valency H x ≤ b) :
    Cardinal.mk (TwoReach H x) ≤ b := by
  classical
  let g : TwoReach H x → (Σ m : TwoMid H x, H.neighborSet m.val.val) :=
    fun y => ⟨⟨⟨y.2.choose,y.2.choose_spec.1⟩,y.2.choose_spec.2.1⟩,
      ⟨y.1,y.2.choose_spec.2.2.1⟩⟩
  have hg : Function.Injective g := by
    intro p q he
    exact Subtype.ext (congrArg (fun z => z.2.val) he)
  have hc : Cardinal.mk (TwoMid H x) ≤ b := (Cardinal.mk_subtype_le _).trans hx
  calc
    Cardinal.mk (TwoReach H x) ≤ Cardinal.mk (Σ m : TwoMid H x, H.neighborSet m.val.val) :=
      Cardinal.mk_le_of_injective hg
    _ = Cardinal.mk (TwoMid H x) * 2 := by
      rw [Cardinal.mk_sigma]
      have heq : (fun m : TwoMid H x => Cardinal.mk (H.neighborSet m.val.val)) =
          (fun _ => 2) := funext fun m => m.2
      rw [heq, Cardinal.sum_const']
    _ ≤ b * b := mul_le_mul' hc ((show (2 : Cardinal.{u}) ≤ ℵ₀ by simp).trans hb)
    _ = b := Cardinal.mul_eq_self hb

def TwoRootFiber (H : SimpleGraph W) (v : W) (b : Cardinal.{u}) :=
  {a : TwoReach H v // valency H a.val = b}

abbrev TwoRootVertex (H : SimpleGraph W) (v : W) (b : Cardinal.{u}) :=
  Σ a : TwoRootFiber H v b, TwoReach H a.val.val

theorem mk_twoRootVertex_le (H : SimpleGraph W) (v : W) (b : Cardinal.{u})
    (hb : ℵ₀ ≤ b) (hv : valency H v ≤ b) :
    Cardinal.mk (TwoRootVertex H v b) ≤ b := by
  have ha : Cardinal.mk (TwoRootFiber H v b) ≤ b :=
    (Cardinal.mk_subtype_le _).trans (mk_twoReach_le H v hb hv)
  rw [Cardinal.mk_sigma]
  calc
    _ ≤ Cardinal.sum (fun _ : TwoRootFiber H v b => b) :=
      Cardinal.sum_le_sum _ _ fun a => mk_twoReach_le H a.val.val hb a.property.le
    _ = Cardinal.mk (TwoRootFiber H v b) * b := Cardinal.sum_const' _ _
    _ ≤ b * b := mul_le_mul' ha le_rfl
    _ = b := Cardinal.mul_eq_self hb

/-- Tagged union of decoded graphs, using ambient distance two, not mere existence
of two-edge walks, for adjacency. -/
noncomputable def twoRootDecode (H : SimpleGraph W) (v : W) (b : Cardinal.{u}) :
    SimpleGraph (TwoRootVertex H v b) where
  Adj p q := p.1 = q.1 ∧ H.edist p.2.val q.2.val = 2
  symm.symm := by
    intro p q h
    exact ⟨h.1.symm, SimpleGraph.edist_comm.trans h.2⟩
  loopless := ⟨by intro p h; simpa using h.2⟩

def intoTwoReach {G : SimpleGraph V} {H : SimpleGraph W}
    (f : doubleSubdivision G ↪g H)
    (hv : PreservesValency (doubleSubdivision G) H f) {x y : V} (h : G.Adj x y) :
    TwoReach H (f (.inl x)) :=
  ⟨f (.inl y),f (.inr (midpoint h)), f.toHom.map_adj (double_adj_mid_left h),
    (hv (.inr _)).symm.trans (double_valency_mid G _),
    f.toHom.map_adj (double_adj_mid_right h), fun he => h.ne.symm (Sum.inl.inj (f.injective he))⟩

/-- Read one original induced coordinate from a fixed root of an arbitrary host. -/
noncomputable def intoTwoRootDecode {U : Type u} (G : SimpleGraph U)
    (T : SimpleGraph V) (H : SimpleGraph W) (k : G ↪g T)
    (f : doubleSubdivision T ↪g H)
    (hv : PreservesValency (doubleSubdivision T) H f)
    (hi : PreservesEDist (doubleSubdivision T) H f)
    (r a : V) (b : Cardinal.{u}) (hra : T.Adj r a) (ha : valency T a = b)
    (hax : ∀ x, T.Adj a (k x)) : G ↪g twoRootDecode H (f (.inl r)) b where
  toFun x := ⟨⟨intoTwoReach f hv hra,
      (hv (.inl a)).symm.trans ((double_valency_old T a).trans ha)⟩,
    intoTwoReach f hv (hax x)⟩
  inj' := by
    intro x y h
    exact k.injective (Sum.inl.inj (f.injective (congrArg (fun p => p.2.val) h)))
  map_rel_iff' := by
    intro x y
    let z : TwoRootFiber H (f (.inl r)) b := ⟨intoTwoReach f hv hra,
      (hv (.inl a)).symm.trans ((double_valency_old T a).trans ha)⟩
    change (z = z ∧ H.edist (f (.inl (k x))) (f (.inl (k y))) = 2) ↔ G.Adj x y
    rw [hi, double_edist_two_iff, k.map_adj_iff]
    simp

#print axioms mk_twoRootVertex_le
#print axioms intoTwoRootDecode

end IU.Root
