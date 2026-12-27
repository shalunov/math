import TestHost1796

/-! One ordered-product obstruction over the full Cohen algebra, simultaneously
for every member of a short family and every precision of its topology. -/
noncomputable section
namespace FixedCardinal.SectionHost
open Cardinal IU1631 IU1632 IU1794
universe u
abbrev K := fixedK.{u}
abbrev C := Cohen.Algebra K.{u}
abbrev Axis := ∀ m : ℕ, Fin (m+2) → Type u
abbrev BitTable (X : Axis.{u}) := ∀ m, (∀ i, X m i) → ℕ → C.{u}
variable {J : Type u}

theorem missed (h : GCH.{u}) (hj : #J < 2 ^ K)
    (n : ℕ) (hn : 2 ≤ n) (D : J → (Fin n → Color K.{u}) → ℕ → C.{u}) :
    ∃ X : Fin n → Type u, (∀ i, #(X i) ≤ fixedTheta) ∧ Nonempty (∀ i, X i) ∧
    ∃ A : (∀ i, X i) → ℕ → C.{u},
      ∀ (j : J) (L : ∀ i, IU179.Face X i → Color K.{u}) (p : C.{u}),
      (∀ x k, p ⊓ A x k = p ⊓ D j (fun i => L i (IU179.erase x i)) k) → p = ⊥ := by
  obtain ⟨S,fs,ns,Y,hS,faces⟩ := (cube_faces h).2.2.2 n hn
  let e := (Fintype.equivFinOfCardEq hS).symm
  let X := fun i => Y (e i)
  let r := Equiv.piCongrLeft Y e
  have ne : Nonempty (Tuple Y) := by
    by_contra! empty
    obtain ⟨w,hw⟩ := faces.ground.obstruction
    have hc : ℵ₀ ≤ K.{u}.ord.cof := by rw [K, fixedK_cof]; exact aleph0_lt_aleph_one.le
    exact hw ⟨fun _ _ => zeroColor hc,fun x => isEmptyElim x⟩
  obtain ⟨A,miss⟩ := block_coefficients faces hj (fun j a => D j (a ∘ e))
  refine ⟨X,fun i => (faces.ground.axes (e i)).le,ne.map r.symm,fun x => A (r x),?_⟩
  intro j L p he
  let read (a : TaggedFace Y) : Color K.{u} :=
    L (e.symm a.1) (fun t => a.2 ⟨e t.val.down, fun ht =>
      t.property (congrArg ULift.up (e.eq_symm_apply.mpr ht))⟩)
  refine miss j read p ?_
  intro x k
  have hh := he (r.symm x) k
  simp only [Equiv.apply_symm_apply] at hh
  refine hh.trans ?_
  have same : ((fun i => read (tag Y x i)) ∘ e) =
      fun i => L i (IU179.erase (r.symm x) i) := by
    funext i
    change (L (e.symm (e i)) (fun t => x (e t.val.down))) = _
    rw [e.symm_apply_apply]
    rfl
  rw [same]

def testsBlocked (G : J → Host C.{u} K) (X : Axis.{u}) (A : BitTable X) : Prop :=
  ∀ (a : J) (i : Color K.{u}), ∃ d : (G a).Compression i,
    ∀ (m : ℕ) (L : ∀ t, IU179.Face (X m) t → ℕ → (G a).H) (p : C.{u}),
    (∀ x k, p ⊓ A m x k = p ⊓ (G a).test d.middle
      ((List.ofFn fun t => L t (IU179.erase x t) k).map (d.repr ∘ d.encode))) → p = ⊥

theorem simultaneous (h : GCH.{u}) (hj : #J < 2 ^ K) (G : J → Host C.{u} K) :
    ∃ (X : Axis.{u}) (A : BitTable X), (∀ m i, #(X m i) ≤ fixedTheta) ∧
      (∀ m, Nonempty (∀ i, X m i)) ∧ testsBlocked G X A := by
  have hi : #(Index C.{u} (Color K)) = K := (index_card _).trans (fixed_cohen h).partitions
  let d (a : J) (i : Color K.{u}) :=
    ((G a).compress hi (fixedK_power h) i).some
  have eq : #(ℕ → Color K.{u}) = #(Color K.{u}) := by
    rw [mk_arrow, lift_uzero, mk_nat, lift_aleph0, Color, mk_ord_toType, K, fixedK_power h]
  obtain ⟨e⟩ := Cardinal.eq.mp eq
  let D (m : ℕ) (j : J × Color K.{u}) (b : Fin (m + 2) → Color K.{u}) (k : ℕ) :=
    (G j.1).test (d j.1 j.2).middle
      (List.ofFn fun t => (d j.1 j.2).repr (e.symm (b t) k))
  have sz : #(J × Color K.{u}) < 2 ^ K := by
    rw [mk_prod, lift_id, lift_id, Color, mk_ord_toType]
    exact mul_lt_of_lt (fixedK_uncountable.le.trans (cantor _).le) hj (cantor _)
  choose X hx ne A miss using fun m : ℕ => missed h sz (m+2) (by omega) (D m)
  refine ⟨X,A,hx,ne,fun a i => ⟨d a i,?_⟩⟩
  intro m L p hp
  refine miss m (a,i) (fun t y => e ((d a i).encode ∘ L t y)) p ?_
  intro x k
  simpa only [D,Equiv.symm_apply_apply,List.map_ofFn,Function.comp_def] using hp x k

end FixedCardinal.SectionHost
