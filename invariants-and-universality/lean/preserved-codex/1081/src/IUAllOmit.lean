import IUAllHartogs
import IUAllRelations

/-!
# Ground table countability and an omitted ordinal code

Only the ground subsets of the carrier are assumed externally countable.
The ordinal is enumerated externally. Its marked membership code is the
same real for every extension in which the ordinal remains uncountable.
-/

set_option autoImplicit false

namespace IU1081

open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet IU1082 IU1082.Conventional

/-- Code each ground table by its image under the ground injection on
the square. Reverse uniqueness on the square recovers every entry. -/
theorem countable_tables {M : Z} (P : InternalForcing M) [Countable (GroundPower P)]
    (B : BoundedOps M) (hs : ∃ F ∈ M, Inj (prod P.carrier P.carrier) P.carrier F) :
    Countable (GroundTable P) := by
  obtain ⟨F,hF,hf⟩ := hs
  let image (T : GroundTable P) :=
    ZFSet.sep (fun p => ∃ x ∈ T.val, pair x p ∈ F) P.carrier
  have mem (T : GroundTable P) : image T ∈ M :=
    B.transfer (.bex (.var 1) (.mem (.pair (.var 0) (.var 1)) (.var 3))) (by decide)
      [T.val,F] (by simp [T.property.1,hF]) P.carrier_mem
      (fun p => ∃ x ∈ T.val, pair x p ∈ F) (fun _ _ => Iff.rfl)
  let encode : GroundTable P → GroundPower P := fun T => ⟨image T,mem T,sep_subset⟩
  have sub {T U : GroundTable P} (h : image T = image U) : T.val ⊆ U.val := by
    intro x hx
    obtain ⟨p,hp,he⟩ := hf.1 x (T.property.2 hx)
    have hi : p ∈ image T := mem_sep.mpr ⟨hp,x,hx,he⟩
    rw [h] at hi
    obtain ⟨y,hy,he'⟩ := (mem_sep.mp hi).2
    rw [hf.2.2 p hp x (T.property.2 hx) y (U.property.2 hy) he he']
    exact hy
  apply Function.Injective.countable (f := encode)
  intro T U h
  have eq : image T = image U := congrArg Subtype.val h
  exact Subtype.ext (ZFSet.ext fun _ => ⟨fun hx => sub eq hx,fun hx => sub eq.symm hx⟩)

def CodedType (k : Z) (b : ℕ → Bool) : Prop :=
  ∃ e : ↥k → ℕ, Function.Injective e ∧
    (∀ i, Counted.marked b i ↔ ∃ x, e x = i) ∧
    ∀ x y, Counted.edge b (e x) (e y) ↔ x.val ∈ y.val

/-- Assign one distinct natural index to each member of the ordinal. -/
private theorem external_enumeration {k : Z} [Countable ↥k] :
    ∃ g, Enumerates k g ∧ CodedType k (Counted.bits k g) := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat ↥k
  let g := ZFSet.range fun x : ↥k => pair x.val (nat (e x))
  have he' (x : ↥k) : pair x.val (nat (e x)) ∈ g :=
    ZFSet.mem_range.mpr ⟨x,rfl⟩
  suffices h : Enumerates k g by
    refine ⟨g,h,e,he,?_,?_⟩
    · intro i
      rw [Counted.marked_iff]
      constructor
      · rintro ⟨x,_,hx⟩
        obtain ⟨y,eq⟩ := ZFSet.mem_range.mp hx
        exact ⟨y,nat_injective (pair_inj.mp eq).2⟩
      · rintro ⟨x,rfl⟩
        exact ⟨_,x.property,he' x⟩
    · intro x y
      rw [Counted.edge_iff h]
      constructor
      · rintro ⟨u,_,v,_,eu,ev,huv⟩
        rwa [h.single (he' x) eu,h.single (he' y) ev]
      · exact fun hxy => ⟨_,x.property,_,y.property,he' x,he' y,hxy⟩
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨_,x.property,e x,rfl⟩
  · intro x hx
    exact ⟨e ⟨x,hx⟩,ZFSet.mem_range.mpr ⟨⟨x,hx⟩,rfl⟩⟩
  · intro n x y hx hy
    obtain ⟨a,ha⟩ := ZFSet.mem_range.mp hx
    obtain ⟨b,hb⟩ := ZFSet.mem_range.mp hy
    obtain ⟨rfl,ea⟩ := pair_inj.mp ha
    obtain ⟨rfl,eb⟩ := pair_inj.mp hb
    exact congrArg Subtype.val (he (nat_injective (ea.trans eb.symm)))

/-- If this marked code belongs to W, recursion in W produces the actual
collapse graph, hence an enumeration of the specified von Neumann ordinal. -/
theorem code_omission {M k Y F : Z} (P : InternalForcing M) [Countable (GroundPower P)]
    (B : BoundedOps M) (hk : k.IsOrdinal) (hy : Y ∈ M)
    (hs : ∀ z ∈ M, z ∈ Y ↔ z ⊆ P.carrier) (hf : Inj k Y F) :
    Countable (↥k) ∧ ∃ g, Enumerates k g ∧ CodedType k (Counted.bits k g) ∧
      ∀ W : Z, Counted.Recursion W → ¬ Counted W k →
      real (Counted.bits k g) ∉ W := by
  choose f hY hF using fun x : ↥k => hf.1 x.val x.property
  have hM (x : ↥k) := B.transitive.mem_trans (hY x) hy
  let code : ↥k → GroundPower P := fun x =>
    ⟨f x,hM x,(hs _ (hM x)).mp (hY x)⟩
  have inj : Function.Injective code := by
    intro x y h
    have eq : f x = f y := congrArg Subtype.val h
    apply Subtype.ext
    exact hf.2.2 _ (hY x) x.val x.property y.val y.property (hF x) (eq.symm ▸ hF y)
  let _ : Countable ↥k := inj.countable
  obtain ⟨g,hg,ht⟩ := external_enumeration (k := k)
  refine ⟨inferInstance,g,hg,ht,?_⟩
  intro W recursion large hc
  have wf : WellFounded (fun i j => i ≠ j ∧ nat (Nat.pair i j) ∈ real (Counted.bits k g)) := by
    simp only [mem_real]
    exact Counted.bits_wf hg
  obtain ⟨d,hd,H⟩ := recursion _ hc wf
  rw [Counted.RecursionGraph.eq hg H] at hd
  exact large ⟨_,hd,Counted.collapsed_enumerates hk hg⟩

end IU1081
