import IU1075Anchor

/-! Exhaust the source by finitely many injective pieces at a time.
The finite target rows only need to agree along the three given moves. -/
namespace IU1075.Anchor
open MeasureTheory MulAction Set Function Filter
open scoped Classical
variable {Y X : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace X] [StandardBorelSpace X]

theorem pieces (S : Set Y) (mS : MeasurableSet S) (f : Y → X)
    (mf : Measurable fun x : S => f x.val)
    (fib : ∀ z, {x ∈ S | f x = z}.Countable) (ne : S.Nonempty) :
    ∃ (p : Y → X) (D : ℕ → Set Y), Measurable p ∧ (∀ x ∈ S, p x = f x) ∧
      Monotone D ∧ (∀ n, MeasurableSet (D n)) ∧
      (∀ n, D n ⊆ S) ∧ (∀ x ∈ S, ∃ n, x ∈ D n) ∧
      ∀ n z, {x ∈ D n | p x = z}.Finite := by
  obtain ⟨x₀,_⟩ := ne
  let p : Y → X := Function.extend Subtype.val (fun x : S => f x.val) (fun _ => f x₀)
  have mp : Measurable p := (MeasurableEmbedding.subtype_coe mS).measurable_extend mf
    measurable_const
  have eq (x) (hx : x ∈ S) : p x = f x :=
    Subtype.val_injective.extend_apply _ _ (⟨x,hx⟩ : S)
  let L := {a : X × Y | a.2 ∈ S ∧ p a.2 = a.1}
  have mL : MeasurableSet L := (measurable_snd mS).inter
    (measurableSet_eq_fun (mp.comp measurable_snd) measurable_fst)
  have ct (z : X) : {x | (z,x) ∈ L}.Countable := by
    apply (fib z).mono
    intro x hx
    exact ⟨hx.1,(eq _ hx.1).symm.trans hx.2⟩
  obtain ⟨B,mB,inj,_,all⟩ :=
    LusinNovikov.exists_disjoint_injOn_fst_iUnion_eq_of_countable_sections mL ct
  let H (k : ℕ) := {x | (p x,x) ∈ B k}
  let D (n : ℕ) := ⋃ k ∈ Iic n, H k
  have d (x : Y) (n : ℕ) : x ∈ D n ↔ ∃ k ≤ n, (p x,x) ∈ B k := by
    simp only [D,H,mem_iUnion,mem_Iic,mem_ofPred_eq,exists_prop]
  refine ⟨p,D,mp,eq,?_,?_,?_,?_,?_⟩
  · intro i j ij x hx
    obtain ⟨k,hk,h⟩ := (d x i).mp hx
    exact (d x j).mpr ⟨k,hk.trans ij,h⟩
  · intro n
    exact MeasurableSet.biUnion (finite_Iic n).countable
      (fun k _ => (mp.prodMk measurable_id) (mB k))
  · intro n x hx
    obtain ⟨k,_,h⟩ := (d x n).mp hx
    have hx' : (p x,x) ∈ L := by rw [←all]; exact mem_iUnion.mpr ⟨k,h⟩
    exact hx'.1
  · intro x hx
    have h : (p x,x) ∈ L := ⟨hx,rfl⟩
    rw [←all] at h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    exact ⟨k,(d x k).mpr ⟨k,le_rfl,hk⟩⟩
  intro n z
  have fn (k : ℕ) : {x | (z,x) ∈ B k}.Finite := by
    apply Set.Subsingleton.finite
    intro x hx y hy
    exact congrArg Prod.snd (inj k (show (z,x) ∈ B k from hx)
      (show (z,y) ∈ B k from hy) rfl)
  apply ((finite_Iic n).biUnion (fun k _ => fn k)).subset
  rintro x ⟨hx,rfl⟩
  obtain ⟨k,hk,h⟩ := (d x n).mp hx
  exact mem_iUnion₂.mpr ⟨k,hk,h⟩

variable {Γ : Type} [Group Γ] [Countable Γ] [MulAction Γ Y] [MeasurableConstSMul Γ Y]

theorem obstruction (μ : Measure Y) [IsProbabilityMeasure μ] [SMulInvariantMeasure Γ Y μ]
    (g : Fin 3 → Γ) (A : Fin 3 → Set Γ) (disj : Pairwise fun i j => Disjoint (A i) (A j))
    (send : ∀ i x, x ∉ A i → g i * x ∈ A i)
    (S : Set Y) (mS : MeasurableSet S) (full : ∀ᵐ x ∂μ, x ∈ S)
    (free : ∀ x ∈ S, ∀ a : Γ, a • x = x → a = 1)
    (f : Y → X) (mf : Measurable fun x : S => f x.val)
    (fib : ∀ z, {x ∈ S | f x = z}.Countable)
    (R : ℕ → X → X → Prop)
    (mR : ∀ n, MeasurableSet {u : X × X | R n u.1 u.2})
    (sym : ∀ n a b, R n a b → R n b a)
    (tr : ∀ n a b c, R n a b → R n b c → R n a c)
    (fin : ∀ n a, {b | R n a b}.Finite)
    (inc : ∀ n a b, R n a b → R (n+1) a b)
    (cover : ∀ i, ∀ᵐ x ∂μ, ∃ n, R n (f x) (f (g i • x))) : False := by
  obtain ⟨p,D,mp,eq,mon,md,sub,all,fd⟩ := pieces S mS f mf fib full.exists
  let V (n : ℕ) (x : Y) := {y ∈ D n | R n (p x) (p y)}
  have fv (n : ℕ) (x : Y) : (V n x).Finite := by
    apply ((fin n (p x)).biUnion (fun z _ => fd n z)).subset
    exact fun y hy => mem_iUnion₂.mpr ⟨p y,hy.2,hy.1,rfl⟩
  have mv (n : ℕ) (a : Γ) : Measurable fun x => a⁻¹ • x ∈ V n x := by
    apply measurableSet_setOfPred.mp
    have ma : Measurable fun x : Y => a⁻¹ • x := measurable_const_smul _
    exact (ma (md n)).inter ((mp.prodMk (mp.comp ma)) (mR n))
  let W (n : ℕ) := {x | ∀ i, x ∈ D n ∧ g i • x ∈ V n x}
  have mono : Monotone W := monotone_nat_of_le_succ fun n x hx i =>
    ⟨mon (Nat.le_succ n) (hx i).1,mon (Nat.le_succ n) (hx i).2.1,inc n _ _ (hx i).2.2⟩
  apply impossible μ W mono
  · have both : ∀ᵐ x ∂μ, ∀ i, g i • x ∈ S :=
      ae_all_iff.mpr fun i => (measurePreserving_smul (g i) μ).quasiMeasurePreserving.ae full
    filter_upwards [full,both,ae_all_iff.mpr cover] with x hx hg hr
    obtain ⟨n,hn⟩ := all x hx
    suffices h : ∀ᶠ k in atTop, ∀ i, x ∈ D k ∧ g i • x ∈ V k x from h.exists
    apply eventually_all.mpr
    intro i
    obtain ⟨m,hm⟩ := all _ (hg i)
    obtain ⟨l,hl⟩ := hr i
    have inR : Monotone (fun k => R k (f x) (f (g i • x))) :=
      monotone_nat_of_le_succ fun k => inc k _ _
    filter_upwards [eventually_ge_atTop n,eventually_ge_atTop m,eventually_ge_atTop l]
      with k h1 h2 h3
    refine ⟨mon h1 hn,mon h2 hm,?_⟩
    rw [eq x hx,eq _ (hg i)]
    exact inR h3 hl
  intro n
  obtain ⟨k,mk,hk⟩ := coordinate (V n) (fv n) (mv n)
  refine bound μ g A disj send k mk (W n) ?_
  intro x hx i
  obtain ⟨dx,dy,e⟩ := hx i
  have e' := sym n _ _ e
  refine hk (g i) x ⟨dx,tr n _ _ _ e e'⟩ ⟨dy,tr n _ _ _ e' e⟩ ?_ (free x (sub n dx))
  ext z
  exact ⟨fun h => ⟨h.1,tr n _ _ _ e' h.2⟩,fun h => ⟨h.1,tr n _ _ _ e h.2⟩⟩

end IU1075.Anchor
