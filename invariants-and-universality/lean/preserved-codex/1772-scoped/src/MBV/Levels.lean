import MBV.Capped

/-! Cofinal levels and the local meaning of the degree bound. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1100000
noncomputable section
universe u
namespace MixedBV

open Set Cardinal Ordinal Order EastonGround SparseSpectrum
variable {P : Type u} [Preorder P] {r : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage r
local notation "I" => Index r

/-- Use the least scale ordinal above a point. The vertices up to a given
level have exactly the corresponding cardinal of the ground scale. -/
theorem levels_exist (hr : r.IsSingular) : Nonempty (Levels r) := by
  classical
  let A := GroundScale.of_singular hr hr.pos
  have mono : Monotone A.ν := by
    intro i j h
    rcases h.eq_or_lt with rfl|hlt
    · exact le_rfl
    exact (le_succ _).trans ((le_succ _).trans
      (spacing_all_lt wellFounded_lt A.spacing hlt).le)
  have above (x : V) : ∃ i, x.toOrd.val.card < A.ν i :=
    A.cofinal _ (Cardinal.lt_ord.mp x.toOrd.property)
  let rank (x : V) := wellFounded_lt.min (fun j : I => x.toOrd.val.card < A.ν j) (above x)
  have level (x : V) (i : I) : rank x ≤ i ↔ x.toOrd.val < (A.ν i).ord := by
    rw [Cardinal.lt_ord]
    constructor
    · intro h
      exact (show x.toOrd.val.card < A.ν (rank x) from
        wellFounded_lt.prop_min (above x)).trans_le (mono h)
    · intro h
      apply le_of_not_gt
      exact wellFounded_lt.not_lt_min {j : I | x.toOrd.val.card < A.ν j}
        (show i ∈ {j : I | x.toOrd.val.card < A.ν j} from h)
  have size (i : I) : #{x | rank x ≤ i} = A.ν i := by
    let X := {x | rank x ≤ i}
    let f (x : X) : DeltaCount.Stage (A.ν i) :=
      Ordinal.ToType.mk ⟨x.val.toOrd.val,(level _ _).1 x.property⟩
    have inj : Function.Injective f := by
      intro x y e
      have eq := (Ordinal.ToType.mk (o := (A.ν i).ord)).injective e
      have val := congrArg Subtype.val eq
      exact Subtype.ext (Ordinal.ToType.mk.symm.injective (Subtype.ext val))
    have surj : Function.Surjective f := by
      intro z
      let x : V := Ordinal.ToType.mk
        ⟨z.toOrd.val,z.toOrd.property.trans (Cardinal.ord_lt_ord.mpr (A.below i))⟩
      have ex : x.toOrd.val = z.toOrd.val := by
        simp only [x,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply]
      have hx : rank x ≤ i := (level _ _).2 (ex.trans_lt z.toOrd.property)
      refine ⟨⟨x,hx⟩,?_⟩
      exact (congrArg Ordinal.ToType.mk (show (⟨x.toOrd.val,(level _ _).1 hx⟩ :
        Iio (A.ν i).ord) = z.toOrd from Subtype.ext ex)).trans (OrderIso.apply_symm_apply _ _)
    exact (Cardinal.mk_congr (Equiv.ofBijective f ⟨inj,surj⟩)).trans (mk_ord_toType _)
  refine ⟨rank,fun i => (size i).trans_lt (A.below i),?_⟩
  intro k hk
  obtain ⟨i,hi⟩ := A.cofinal k hk
  exact ⟨i,hi.le.trans_eq (size i).symm⟩

/-- Place a short, possibly partial enumeration in the slots from a
single level. An empty domain requires no default vertex or default slot. -/
private theorem place_slots (l : Levels r) {k : Cardinal.{u}} (hk : k < r)
    (f : DeltaCount.Stage k → V → B)
    (hf : ∀ i y z, y ≠ z → Disjoint (f i y) (f i z)) :
    ∃ i : I, ∃ g : V → V → B, (∀ a y z, y ≠ z → Disjoint (g a y) (g a z)) ∧
      ∀ y, (⨆ j, f j y) ≤ ⨆ a : {a // l.rank a ≤ i}, g a.val y := by
  obtain ⟨i,hi⟩ := l.wide k hk
  obtain ⟨e⟩ := (Cardinal.le_def (DeltaCount.Stage k) {a // l.rank a ≤ i}).1
    ((mk_ord_toType _).trans_le hi)
  let g (a y : V) := ⨆ j : {j // (e j).val = a}, f j.val y
  refine ⟨i,g,?_,?_⟩
  · intro a y z ne
    apply disjoint_iff_inf_le.2
    unfold g
    rw [iSup_inf_eq]
    apply iSup_le
    intro j
    rw [inf_iSup_eq]
    apply iSup_le
    intro b
    have eq : j.val = b.val := e.injective (Subtype.ext (j.property.trans b.property.symm))
    rw [eq]
    exact disjoint_iff_inf_le.1 (hf _ y z ne)
  · intro y
    apply iSup_le
    intro j
    exact le_iSup_of_le (e j)
      (le_iSup_of_le (⟨j,rfl⟩ : {b // (e b).val = (e j).val}) le_rfl)

/-- Every vertex admits an enumeration by fewer than r slots locally.
The bound and the enumeration can both depend on the strengthening. -/
theorem capped_iff (l : Levels r) (G : BooleanSimpleGraph B V) :
    Capped l G ↔ ∀ x (p : P), ∃ q ≤ p, ∃ k : Cardinal.{u}, k < r ∧
      ∃ f : DeltaCount.Stage k → V → B,
        (∀ i y z, y ≠ z → Disjoint (f i y) (f i z)) ∧
        ∀ y, condition q ⊓ G.bit x y ≤ ⨆ i, f i y := by
  classical
  constructor
  · rintro ⟨tag,port,ht,hd,hc⟩ x p
    obtain ⟨q,hq,i,hi⟩ := condition_choose (p := p) (D := tag x) (le_top.trans (ht x).ge)
    let S := {a | l.rank a ≤ i}
    obtain ⟨e⟩ := (Cardinal.eq (α := DeltaCount.Stage #S) (β := S)).1 (mk_ord_toType _)
    refine ⟨q,hq,#S,l.small i,fun j => port x (e j).val,fun j => hd x (e j).val,?_⟩
    intro y
    apply ((inf_le_inf hi le_rfl).trans (hc x y i)).trans
    apply iSup_le
    intro a
    exact le_iSup_of_le (e.symm a) (by simp only [e.apply_symm_apply,le_refl])
  · intro h
    have localSlots (x : V) (p : P) :
        ∃ q ≤ p, ∃ i : I, ∃ g : V → V → B,
          (∀ a y z, y ≠ z → Disjoint (g a y) (g a z)) ∧
          ∀ y, condition q ⊓ G.bit x y ≤ ⨆ a : {a // l.rank a ≤ i}, g a.val y := by
      obtain ⟨q,hq,k,hk,f,hf,hc⟩ := h x p
      obtain ⟨i,g,hg,he⟩ := place_slots l hk f hf
      exact ⟨q,hq,i,g,hg,fun y => (hc y).trans (he y)⟩
    choose q hq b g hg hc using localSlots
    have cover (x : V) : (⨆ p, condition (q x p)) = ⊤ := by
      apply eq_top_of_all_roSet
      intro p
      rw [roSet_iSup]
      intro s _
      exact ⟨q x s,hq x s,s,(condition_le_iff _ _).1 le_rfl⟩
    choose d ht hu hd using fun x => arbitrary_cover_partition (fun p => condition (q x p)) (cover x)
    let tag (x : V) (i : I) := ⨆ p : {p // b x p = i}, d x p.val
    let port (x a y : V) := ⨆ p : P, d x p ⊓ g x p a y
    refine ⟨tag,port,?_,?_,?_⟩
    · intro x
      apply top_unique
      apply (ht x).ge.trans
      apply iSup_le
      intro p
      exact le_iSup_of_le (b x p)
        (le_iSup_of_le (⟨p,rfl⟩ : {s // b x s = b x p}) le_rfl)
    · intro x a y z ne
      apply disjoint_iff_inf_le.2
      unfold port
      rw [iSup_inf_eq]
      apply iSup_le
      intro p
      rw [inf_iSup_eq]
      apply iSup_le
      intro s
      rcases eq_or_ne p s with rfl|hps
      · exact (inf_le_inf inf_le_right inf_le_right).trans
          (disjoint_iff_inf_le.1 (hg x p a y z ne))
      exact (inf_le_inf inf_le_left inf_le_left).trans (disjoint_iff_inf_le.1 (hd x p s hps))
    · intro x y i
      unfold tag
      rw [iSup_inf_eq]
      apply iSup_le
      rintro ⟨p,rfl⟩
      have h' := (inf_le_inf (hu x p) le_rfl).trans (hc x p y)
      apply (le_inf inf_le_left h').trans
      rw [inf_iSup_eq]
      apply iSup_mono
      intro a
      exact le_iSup (fun s => d x s ⊓ g x s a.val y) p

/-- A ground support of size below r at each vertex suffices. -/
theorem capped_of_small (l : Levels r) {G : BooleanSimpleGraph B V}
    (h : ∀ x, #{y | G.bit x y ≠ ⊥} < r) : Capped l G := by
  classical
  apply (capped_iff l G).2
  intro x p
  let S := {y | G.bit x y ≠ ⊥}
  obtain ⟨e⟩ := (Cardinal.eq (α := DeltaCount.Stage #S) (β := S)).1 (mk_ord_toType _)
  let f (i : DeltaCount.Stage #S) (y : V) : B := if (e i).val = y then ⊤ else ⊥
  refine ⟨p,le_rfl,#S,h x,f,?_,?_⟩
  · intro i y z ne
    by_cases he : (e i).val = y
    · rw [show f i z = ⊥ from ite_eq_right (fun h' => ne (he.symm.trans h'))]
      exact disjoint_bot_right
    rw [show f i y = ⊥ from ite_eq_right he]
    exact disjoint_bot_left
  · intro y
    by_cases he : G.bit x y = ⊥
    · rw [he,inf_bot_eq]
      exact bot_le
    apply le_iSup_of_le (e.symm ⟨y,he⟩)
    unfold f
    rw [e.apply_symm_apply,ite_eq_left rfl]
    exact le_top

#print axioms levels_exist
#print axioms capped_iff
#print axioms capped_of_small
end MixedBV
end
