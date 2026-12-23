
import IUPrintedIntervalDegrees
import Mathlib.SetTheory.Ordinal.Principal

/-! Existence of the book's disjoint, spaced address ladders, with
positive finite tails divisible by three. -/
universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Order Ordinal MeasureTheory Filter Topology
noncomputable section

abbrev LimitRank (a : Ordinal.{u}) := {r : Rank a // IsSuccLimit r.1}

def ordinalBump (p : Ordinal.{u}) := (3 : Ordinal.{u}) * (p+1)

theorem ordinalBump_above (p : Ordinal.{u}) : p < ordinalBump p := by
  unfold ordinalBump
  calc
    p < p+1 := by simpa only [succ_eq_add_one] using Order.lt_succ p
    _ = 1*(p+1) := (one_mul _).symm
    _ ≤ 3*(p+1) := by gcongr; norm_num

theorem ordinalBump_below {p r : Ordinal.{u}} (hr : IsSuccLimit r) (hp : p < r) :
    ordinalBump p < r := by
  have h₁ : p+1 < r := by simpa only [succ_eq_add_one] using hr.succ_lt hp
  have h3 : (0 : Ordinal.{u}) < 3 := by norm_num
  have h3' : (3 : Ordinal.{u}) < ω := by exact_mod_cast natCast_lt_omega0 3
  calc
    ordinalBump p < 3*r := mul_lt_mul_of_pos_left h₁ h3
    _ = r := mul_omega0_dvd h3 h3' (isSuccPrelimit_iff_omega0_dvd.1 hr.isSuccPrelimit)

theorem ordinalBump_successor (p : Ordinal.{u}) : ∃ q, q+1 = ordinalBump p := by
  refine ⟨3*p+2,?_⟩
  rw [ordinalBump,mul_add, mul_one,add_assoc]
  congr 1

theorem ordinalBump_spacing {p q : Ordinal.{u}} (hpq : ordinalBump p < ordinalBump q) :
    ordinalBump p + 2 < ordinalBump q := by
  have he : p < q := by
    by_contra h
    have hqp : q ≤ p := le_of_not_gt h
    have h' : ordinalBump q ≤ ordinalBump p := by unfold ordinalBump; gcongr
    exact hpq.not_ge h'
  have h : p+1 ≤ q := by simpa only [succ_eq_add_one] using Order.succ_le_of_lt he
  have hc : ordinalBump p + 3 ≤ ordinalBump q := by
    unfold ordinalBump
    have hh : (3 : Ordinal.{u})*(p+1)+3 = 3*((p+1)+1) := by
      exact ((mul_add (3 : Ordinal.{u}) (p+1) 1).trans (by rw [mul_one])).symm
    rw [hh]
    gcongr
  have h23 : (2 : Ordinal.{u}) < 3 := by exact_mod_cast (show (2 : ℕ) < 3 from by decide)
  exact ((add_lt_add_iff_left _).mpr h23).trans_le hc

theorem ordinalBump_multipleTail (p : Ordinal.{u}) :
    ∃ q : Ordinal.{u}, ∃ n : ℕ, ordinalBump p = ω*q + ((3*(n+1) : ℕ) : Ordinal.{u}) := by
  obtain ⟨n,hn⟩ := lt_omega0.1 (mod_lt p omega0_ne_zero)
  refine ⟨p/ω,n,?_⟩
  have h : p = ω*(p/ω) + (n : Ordinal.{u}) :=
    (div_add_mod p ω).symm.trans (by rw [← hn])
  have ht : (3 : Ordinal.{u}) * (ω*(p/ω)) = ω*(p/ω) :=
    mul_omega0_dvd (by norm_num) (by exact_mod_cast natCast_lt_omega0 3) ⟨p/ω,rfl⟩
  unfold ordinalBump
  nth_rw 1 [h]
  rw [add_assoc,mul_add,ht]
  push_cast
  rfl

def lowerHistory (r : Ordinal.{u}) (k : ℕ) (f : ∀ i, i < k → Ordinal.{u}) : Ordinal.{u} := by
  classical
  exact (Finset.range k).attach.sup fun i =>
    let x := f i.1 (Finset.mem_range.mp i.2)
    if x < r then x else 0

theorem lowerHistory_lt {r : Ordinal.{u}} (hr : 0 < r) (k : ℕ)
    (f : ∀ i, i < k → Ordinal.{u}) : lowerHistory r k f < r := by
  classical
  unfold lowerHistory
  refine (Finset.sup_lt_iff hr).2 fun i _ => ?_
  dsimp only
  split_ifs with h
  · exact h
  · exact hr

theorem lowerHistory_ge {r : Ordinal.{u}} {k : ℕ} (f : ∀ i, i < k → Ordinal.{u})
    (i : ℕ) (hi : i < k) (hr : f i hi < r) : f i hi ≤ lowerHistory r k f := by
  classical
  unfold lowerHistory
  let j : {i // i ∈ Finset.range k} := ⟨i,Finset.mem_range.mpr hi⟩
  have H := Finset.le_sup
    (f := fun i : {t // t ∈ Finset.range k} =>
      if f i.1 (Finset.mem_range.mp i.2) < r then f i.1 (Finset.mem_range.mp i.2) else 0)
    ((Finset.range k).mem_attach j)
  simpa [j,hr] using H

def firstCodedLimit {a : Ordinal.{u}} (code : LimitRank a → ℕ)
    (k : ℕ) (h : ∃ r, code r = k.unpair.1) : LimitRank a :=
  h.choose

def allocateAddress {a : Ordinal.{u}} (code : LimitRank a → ℕ) (k : ℕ)
    (f : ∀ i, i < k → Ordinal.{u}) : Ordinal.{u} := by
  classical
  exact if h : ∃ (r : LimitRank a), code r = k.unpair.1 then
    let r := firstCodedLimit code k h
    ordinalBump (max (defaultLadderSystem.stages r.1.1 r.2 k.unpair.2).1 (lowerHistory r.1.1 k f))
  else 0

def addressBank {a : Ordinal.{u}} (code : LimitRank a → ℕ) (k : ℕ) : Ordinal.{u} :=
  Nat.strongRecOn (motive := fun _ => Ordinal.{u}) k (allocateAddress code)

theorem addressBank_eq {a : Ordinal.{u}} (code : LimitRank a → ℕ) (k : ℕ) :
    addressBank code k = allocateAddress code k (fun i _ => addressBank code i) :=
  Nat.strongRecOn_eq (allocateAddress code) k

def demandIndex {a : Ordinal.{u}} (code : LimitRank a → ℕ) (r : LimitRank a) (n : ℕ) : ℕ :=
  Nat.pair (code r) n

theorem addressBank_at {a : Ordinal.{u}} (code : LimitRank a → ℕ) (hi : Injective code)
    (r : LimitRank a) (n : ℕ) :
    addressBank code (demandIndex code r n) =
      ordinalBump (max (defaultLadderSystem.stages r.1.1 r.2 n).1
        (lowerHistory r.1.1 (demandIndex code r n) (fun i _ => addressBank code i))) := by
  classical
  let k := demandIndex code r n
  have he : k.unpair = (code r,n) := Nat.unpair_pair _ _
  have hx : ∃ (r : LimitRank a), code r = k.unpair.1 := ⟨r,congrArg Prod.fst he.symm⟩
  change addressBank code k = _
  rw [addressBank_eq,allocateAddress,dite_eq_left hx]
  have hrs : firstCodedLimit code k hx = r :=
    hi (hx.choose_spec.trans (congrArg Prod.fst he))
  have hz := congrArg (fun t : LimitRank a => ordinalBump
    (max (defaultLadderSystem.stages t.1.1 t.2 k.unpair.2).1
      (lowerHistory t.1.1 k (fun i _ => addressBank code i)))) hrs
  exact hz.trans (by rw [congrArg Prod.snd he])

theorem addressBank_bound {a : Ordinal.{u}} (code : LimitRank a → ℕ) (hi : Injective code)
    (r : LimitRank a) (n : ℕ) :
    addressBank code (demandIndex code r n) < r.1.1 := by
  rw [addressBank_at code hi r n]
  exact ordinalBump_below r.2
    (max_lt (defaultLadderSystem.stages r.1.1 r.2 n).2 (lowerHistory_lt r.2.pos _ _))

theorem addressBank_cofinal {a : Ordinal.{u}} (code : LimitRank a → ℕ) (hi : Injective code)
    (r : LimitRank a) (n : ℕ) :
    (defaultLadderSystem.stages r.1.1 r.2 n).1 ≤ addressBank code (demandIndex code r n) := by
  rw [addressBank_at code hi r n]
  exact (le_max_left _ _).trans (ordinalBump_above _).le

theorem addressBank_previous {a : Ordinal.{u}} (code : LimitRank a → ℕ) (hi : Injective code)
    (r : LimitRank a) (n : ℕ) (k : ℕ)
    (hk : k < demandIndex code r n) (hkr : addressBank code k < r.1.1) :
    addressBank code k < addressBank code (demandIndex code r n) := by
  rw [addressBank_at code hi r n]
  exact ((lowerHistory_ge (fun i _ => addressBank code i) k hk hkr).trans
    (le_max_right _ _)).trans_lt (ordinalBump_above _)

theorem addressBank_strictMono {a : Ordinal.{u}} (code : LimitRank a → ℕ) (hi : Injective code)
    (r : LimitRank a) : StrictMono (fun n => addressBank code (demandIndex code r n)) :=
  fun i j hij => addressBank_previous code hi r j _ (Nat.pair_lt_pair_right _ hij)
    (addressBank_bound code hi r i)

theorem addressBank_disjoint {a : Ordinal.{u}} (code : LimitRank a → ℕ) (hi : Injective code)
    (r s : LimitRank a) (n m : ℕ)
    (he : addressBank code (demandIndex code r n) = addressBank code (demandIndex code s m)) :
    r = s ∧ n = m := by
  have H (r s : LimitRank a) (n m : ℕ)
      (hlt : demandIndex code r n < demandIndex code s m)
      (he : addressBank code (demandIndex code r n) = addressBank code (demandIndex code s m)) :
      False := by
    have h' := he.trans_lt (addressBank_bound code hi s m)
    exact (addressBank_previous code hi s m _ hlt h').ne he
  obtain h | h | h := lt_trichotomy (demandIndex code r n) (demandIndex code s m)
  · exact (H r s n m h he).elim
  · have hh : (code r,n) = (code s,m) := Nat.pairEquiv.injective h
    exact ⟨hi (congrArg Prod.fst hh),congrArg Prod.snd hh⟩
  · exact (H s r m n h he.symm).elim

def addressedLadderSystem {a : Ordinal.{u}} (code : LimitRank a → ℕ) (hi : Injective code) :
    LadderSystem.{u} where
  stages := fun r hr n => by
    classical
    exact if ha : r < a then
      ⟨addressBank code (demandIndex code ⟨⟨r,ha⟩,hr⟩ n),addressBank_bound code hi ⟨⟨r,ha⟩,hr⟩ n⟩
    else defaultLadderSystem.stages r hr n
  increasing := by
    intro r hr n m hnm
    classical
    by_cases h : r < a
    · exact (show _ < _ from by
        simp only [dite_eq_left h]
        exact addressBank_strictMono code hi ⟨⟨r,h⟩,hr⟩ hnm)
    · simp only [dite_eq_right h]
      exact defaultLadderSystem.increasing r hr hnm
  cofinal := by
    intro r hr hc p hp
    classical
    by_cases h : r < a
    · obtain ⟨n,hn⟩ := defaultLadderSystem.cofinal r hr hc p hp
      refine ⟨n,?_⟩
      simp only [dite_eq_left h]
      exact hn.trans (addressBank_cofinal code hi ⟨⟨r,h⟩,hr⟩ n)
    · simp only [dite_eq_right h]
      exact defaultLadderSystem.cofinal r hr hc p hp

theorem addressedLadder_value {a : Ordinal.{u}} (code : LimitRank a → ℕ) (hi : Injective code)
    (r : Rank a) (hr : IsSuccLimit r.1) (n : ℕ) :
    ((addressedLadderSystem code hi).stages r.1 hr n).1 = addressBank code (demandIndex code ⟨r,hr⟩ n) := by
  classical
  change (if ha : r.1 < a then
      (⟨addressBank code (demandIndex code ⟨⟨r.1,ha⟩,hr⟩ n),
        addressBank_bound code hi ⟨⟨r.1,ha⟩,hr⟩ n⟩ : Iio r.1)
    else defaultLadderSystem.stages r.1 hr n).1 = _
  rw [dite_eq_left (show r.1 < a from r.2)]

def literalWordSplit (n : ℕ) : ((Fin (n+1) → ℕ)) ≃ ((Fin n → ℕ) × ℕ) where
  toFun x := (Fin.init x,x (Fin.last n))
  invFun x := Fin.snoc x.1 x.2
  left_inv := Fin.snoc_init_self
  right_inv := fun x => by rcases x with ⟨x,i⟩; simp only [Fin.init_snoc,Fin.snoc_last]

def fullWordCode : ∀ n : ℕ, (Fin (n+1) → ℕ) ≃ ℕ
  | 0 => ⟨fun f => f 0,fun n _ => n,fun f => funext fun i => congrArg f (Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.2)).symm),
      fun _ => rfl⟩
  | n+1 => (literalWordSplit (n+1)).trans ((Equiv.prodCongr (fullWordCode n) (Equiv.refl ℕ)).trans Nat.pairEquiv)

def literalPrintedSchedule {a : Ordinal.{u}} (code : LimitRank a → ℕ) (hi : Injective code) :
    PrintedSchedule (addressedLadderSystem code hi) a where
  successors := by
    intro r hr n
    rw [addressedLadder_value code hi, addressBank_at code hi]
    exact ordinalBump_successor _
  disjoint := by
    intro r s hr hs n m h
    simp only [addressedLadder_value code hi] at h
    obtain ⟨hr',hn⟩ := addressBank_disjoint code hi ⟨r,hr⟩ ⟨s,hs⟩ n m h
    exact ⟨congrArg Subtype.val hr',hn⟩
  words := fun _ => fullWordCode

/-- The actual book schedule exists at every countable height: all
rungs are positive successors with positive finite tails divisible
by three, and different selected rung ranks differ by more than two
successor steps. -/
theorem existsLiteralSpacedSchedule (a : Ordinal.{u}) (hc : Countable (Iio a)) :
    ∃ L : LadderSystem.{u}, ∃ _S : PrintedSchedule L a,
      (∀ r : Rank a, ∀ h : IsSuccLimit r.1, ∀ n,
        ∃ q : Ordinal.{u}, ∃ d : ℕ, (L.stages r.1 h n).1 = ω*q + ((3*(d+1) : ℕ) : Ordinal.{u})) ∧
      (∀ r s : Rank a, ∀ hr : IsSuccLimit r.1, ∀ hs : IsSuccLimit s.1, ∀ n m,
        (L.stages r.1 hr n).1 < (L.stages s.1 hs m).1 →
        (L.stages r.1 hr n).1 + 2 < (L.stages s.1 hs m).1) := by
  have : Countable (Rank a) := hc
  obtain ⟨code,hi⟩ := Countable.exists_injective_nat (LimitRank a)
  refine ⟨addressedLadderSystem code hi,literalPrintedSchedule code hi,?_,?_⟩
  · intro r hr n
    rw [addressedLadder_value code hi,addressBank_at code hi]
    exact ordinalBump_multipleTail _
  · intro r s hr hs n m h
    simp only [addressedLadder_value code hi,addressBank_at code hi] at h ⊢
    exact ordinalBump_spacing h


abbrev FixedRawPrefixSpace {a : Ordinal.{u}} (D : DiagramSpec a) (γ : Ordinal.{u})
    (x₀ : Diagram D) := {x : Diagram D // ∀ r : Rank a, r.1 < γ → x r = x₀ r}

def remainingRostersEq {a : Ordinal.{u}} (D : DiagramSpec a) (γ θ : Ordinal.{u})
    (x y : Diagram D) : Prop :=
  ∀ r : Rank a, γ ≤ r.1 → r.1 < θ → rosterEq D x y r

theorem fixedRawPrefix_same {L : LadderSystem.{u}} {a γ : Ordinal.{u}}
    (hc : Countable (Iio a)) (D : DiagramSpec a) (x₀ : Diagram D)
    (x y : FixedRawPrefixSpace D γ x₀) : Prefix D γ x.1 y.1 := by
  intro r hr
  have he (s : Rank a) (hs : s.1 ≤ r.1) : y.1 s = x.1 s :=
    (y.2 s (hs.trans_lt hr)).trans (x.2 s (hs.trans_lt hr)).symm
  have eq := vertexEq_dependsOnPrefix D x.1 y.1 x.1 x.1 r (fun _ _ => rfl) he
  exact ⟨fun i => ⟨i,(eq i i).2 ((readsFullVertex L hc D r).equivalence.refl (x.1,i))⟩,
    fun j => ⟨j,(eq j j).2 ((readsFullVertex L hc D r).equivalence.refl (x.1,j))⟩⟩

theorem fixedRawPrefix_remaining {L : LadderSystem.{u}} {a γ θ : Ordinal.{u}}
    (hc : Countable (Iio a)) (D : DiagramSpec a) (x₀ : Diagram D)
    (x y : FixedRawPrefixSpace D γ x₀) :
    Prefix D θ x.1 y.1 ↔ remainingRostersEq D γ θ x.1 y.1 := by
  constructor
  · exact fun h r _ hr => h r hr
  · intro h r hr
    obtain h₀ | h₁ := lt_or_ge r.1 γ
    · exact fixedRawPrefix_same (L:=L) hc D x₀ x y r h₀
    · exact h r h₁ hr

/-- Separate exact endpoint on the literal subspace of raw completions:
the equivalence is equality of the interval rosters, not the full raw
coordinates or just an upper bound on a larger equivalence class. -/
theorem literalFixedPrefixIntervalDegree {L : LadderSystem.{u}} {a γ θ : Ordinal.{u}}
    (hc : Countable (Iio a)) (S : PrintedSchedule L a)
    (x₀ : Diagram (printedDiagramSpec S)) (G : goodAnchoring (printedDiagramSpec S) γ x₀)
    (hγ : γ < θ) (hθ : θ ≤ a) :
    (∃ f : (FS L (θ-γ)).carrier → FixedRawPrefixSpace (printedDiagramSpec S) γ x₀,
      Measurable f ∧ ∀ x y, (FS L (θ-γ)).rel x y ↔
        remainingRostersEq (printedDiagramSpec S) γ θ (f x).1 (f y).1) ∧
    (∃ f : FixedRawPrefixSpace (printedDiagramSpec S) γ x₀ → (FS L (θ-γ)).carrier,
      Measurable f ∧ ∀ x y, remainingRostersEq (printedDiagramSpec S) γ θ x.1 y.1 ↔
        (FS L (θ-γ)).rel (f x) (f y)) := by
  let D := printedDiagramSpec S
  obtain ⟨⟨f,hf,hfe,hfix⟩,⟨g,hg,hge⟩⟩ := printedRawIntervalDegree hc S x₀ G hγ hθ
  let F : (FS L (θ-γ)).carrier → FixedRawPrefixSpace D γ x₀ := fun x => ⟨(f x).1,hfix x⟩
  let I : FixedRawPrefixSpace D γ x₀ → PrefixClass D γ x₀ :=
    fun x => ⟨x.1,fixedRawPrefix_same (L:=L) hc D x₀ x ⟨x₀,fun _ _ => rfl⟩⟩
  refine ⟨⟨F,hf.subtype_val.subtype_mk,fun x y =>
    (hfe x y).trans (fixedRawPrefix_remaining (L:=L) hc D x₀ (F x) (F y))⟩,?_⟩
  exact ⟨g ∘ I,hg.comp measurable_subtype_coe.subtype_mk,
    fun x y => (fixedRawPrefix_remaining (L:=L) hc D x₀ x y).symm.trans (hge (I x) (I y))⟩

/-- Concrete, nonvacuous realization of every clause of the printed
interval theorem, with a single literal permitted address schedule at
the chosen countable height. -/
structure InstantiatedPrintedIntervalTheorem (a : Ordinal.{u}) where
  L : LadderSystem.{u}
  schedule : PrintedSchedule L a
  finiteTails : ∀ r : Rank a, ∀ h : IsSuccLimit r.1, ∀ n,
    ∃ q : Ordinal.{u}, ∃ d : ℕ, (L.stages r.1 h n).1 = ω*q + ((3*(d+1) : ℕ) : Ordinal.{u})
  spacing : ∀ r s : Rank a, ∀ hr : IsSuccLimit r.1, ∀ hs : IsSuccLimit s.1, ∀ n m,
    (L.stages r.1 hr n).1 < (L.stages s.1 hs m).1 →
    (L.stages r.1 hr n).1 + 2 < (L.stages s.1 hs m).1
  initial : ∀ b : Ordinal.{u}, 0 < b → b ≤ a →
    (∃ f : (FS L b).carrier → Diagram (printedDiagramSpec schedule), Measurable f ∧
      ∀ x y, (FS L b).rel x y ↔ Prefix (printedDiagramSpec schedule) b (f x) (f y)) ∧
    (∃ f : Diagram (printedDiagramSpec schedule) → (FS L b).carrier, Measurable f ∧
      ∀ x y, Prefix (printedDiagramSpec schedule) b x y ↔ (FS L b).rel (f x) (f y))
  interval : ∀ γ θ : Ordinal.{u}, ∀ x₀ : Diagram (printedDiagramSpec schedule),
    goodAnchoring (printedDiagramSpec schedule) γ x₀ → γ < θ → θ ≤ a →
    (∃ f : (FS L (θ-γ)).carrier → PrefixClass (printedDiagramSpec schedule) γ x₀, Measurable f ∧
      (∀ x y, (FS L (θ-γ)).rel x y ↔ Prefix (printedDiagramSpec schedule) θ (f x).1 (f y).1) ∧
      ∀ x (r : Rank a), r.1 < γ → (f x).1 r = x₀ r) ∧
    (∃ f : PrefixClass (printedDiagramSpec schedule) γ x₀ → (FS L (θ-γ)).carrier, Measurable f ∧
      ∀ x y, Prefix (printedDiagramSpec schedule) θ x.1 y.1 ↔ (FS L (θ-γ)).rel (f x) (f y))
  fixedRaw : ∀ γ θ : Ordinal.{u}, ∀ x₀ : Diagram (printedDiagramSpec schedule),
    goodAnchoring (printedDiagramSpec schedule) γ x₀ → γ < θ → θ ≤ a →
    (∃ f : (FS L (θ-γ)).carrier → FixedRawPrefixSpace (printedDiagramSpec schedule) γ x₀,
      Measurable f ∧ ∀ x y, (FS L (θ-γ)).rel x y ↔
        remainingRostersEq (printedDiagramSpec schedule) γ θ (f x).1 (f y).1) ∧
    (∃ f : FixedRawPrefixSpace (printedDiagramSpec schedule) γ x₀ → (FS L (θ-γ)).carrier,
      Measurable f ∧ ∀ x y, remainingRostersEq (printedDiagramSpec schedule) γ θ x.1 y.1 ↔
        (FS L (θ-γ)).rel (f x) (f y))
  generic : ∀ γ : Ordinal.{u}, ∀ᶠ x : RawPrefix (printedDiagramSpec schedule) γ in residual _,
    goodAnchoring (printedDiagramSpec schedule) γ (completeRawPrefix (printedDiagramSpec schedule) x)
  upper : ∀ γ θ : Ordinal.{u}, θ ≤ a → ∀ x₀ : Diagram (printedDiagramSpec schedule),
    Reads (fun (x y : PrefixClass (printedDiagramSpec schedule) γ x₀) =>
      Prefix (printedDiagramSpec schedule) θ x.1 y.1) (IntervalCode L (θ-γ))
  zero : ∀ γ : Ordinal.{u}, ∀ x₀ : Diagram (printedDiagramSpec schedule),
    ∀ x y : PrefixClass (printedDiagramSpec schedule) γ x₀, Prefix (printedDiagramSpec schedule) γ x.1 y.1

/-- Book Theorem 4.2.2 with the book's spaced ladders built, not assumed.
Only countability of the height is an input. -/
def instantiatedPrintedIntervalTheorem (a : Ordinal.{u}) (hc : Countable (Iio a)) :
    InstantiatedPrintedIntervalTheorem a := by
  let w := existsLiteralSpacedSchedule a hc
  let L := w.choose
  let S := w.choose_spec.choose
  have h := w.choose_spec.choose_spec
  exact {
    L := L
    schedule := S
    finiteTails := h.1
    spacing := h.2
    initial := fun _ h₀ h₁ => printedRawInitialDegree h₀ h₁ hc S
    interval := fun _ _ x G h₀ h₁ => printedRawIntervalDegree hc S x G h₀ h₁
    fixedRaw := fun _ _ x G h₀ h₁ => literalFixedPrefixIntervalDegree hc S x G h₀ h₁
    generic := goodRawPrefixesComeager (L:=L) hc (printedDiagramSpec S)
    upper := wholePrefixClassUpper L hc (printedDiagramSpec S)
    zero := fun _ => zeroIntervalTrivial (L:=L) hc (printedDiagramSpec S) }

end
end InvariantsUniversality.Chapter4.Interval
