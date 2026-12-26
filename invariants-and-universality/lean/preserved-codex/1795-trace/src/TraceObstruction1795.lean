import TraceAssembly1795

/-! Why the scoped donor cannot be read by simply forgetting 'Own'.
On countable traces one unrestricted ordinary decoder suffices. -/
noncomputable section
namespace IU1795
open Cardinal IU1631 IU1794 IU1794.Extension
universe u
variable {κ θ : Cardinal.{u}} {I : Type u}

/-- A face carries its number and the values opposite all smaller numbers,
including its own. -/
abbrev Packet (κ : Cardinal.{u}) := Σ n : ℕ, Fin (n+1) → Color κ

theorem packetCode (hk : ℵ₀ ≤ κ) : Nonempty (Packet κ ↪ Color κ) := by
  apply (Cardinal.le_def _ _).mp
  rw [mk_ord_toType]
  apply IU179.countSigma hk
  intro n
  rw [mk_arrow,mk_ord_toType,mk_fin,lift_uzero,lift_natCast,power_natCast]
  exact power_nat_le hk

def lookup (a b : Packet κ) : Color κ :=
  if h : a.1 ≤ b.1 then b.2 ⟨a.1,Nat.lt_succ_of_le h⟩ else a.2 ⟨b.1,Nat.lt_succ_of_le (le_of_not_ge h)⟩

/-- One ordinary decoder on *all* tables on the two numbered projections.
The labels, including their finite payloads, can depend on the table. -/
theorem oneDecoder {X : I → Type u} [Finite I] [Nontrivial I]
    (hk : ℵ₀ ≤ κ) (hx : ∀ i, #(X i) ≤ ℵ₀) :
    ∃ D : (I → Color κ) → Color κ,
      ∀ A : Tuple X → Color κ, ReadsFaces X κ D A := by
  classical
  have slots (i : I) : ∃ c : Face X i → ℕ, Function.Injective c := by
    have : Countable (Face X i) := mk_le_aleph0_iff.mp (IU179.finitePi le_rfl
      (fun j : {j : I // j ≠ i} => hx j.val))
    exact Countable.exists_injective_nat _
  choose c cinj using slots
  obtain ⟨i,j,ne⟩ := exists_pair_ne I
  let keyPair (x : Tuple X) := (c i (dropFace X i x), c j (dropFace X j x))
  have hinj : Function.Injective keyPair := by
    intro x y e
    by_contra h
    exact ne (shared_face h (cinj i (congrArg Prod.fst e)) (cinj j (congrArg Prod.snd e)))
  obtain ⟨enc⟩ := packetCode hk
  have : Nonempty (Packet κ) := ⟨⟨0,fun _ => zeroColor hk⟩⟩
  let dec := Function.invFun enc
  have de : ∀ a, dec (enc a) = a := Function.leftInverse_invFun enc.injective
  refine ⟨fun a => lookup (dec (a i)) (dec (a j)),fun A => ?_⟩
  let val (w : ℕ × ℕ) : Color κ :=
    if h : ∃ x, keyPair x = w then A h.choose else zeroColor hk
  have read (x : Tuple X) : val (keyPair x) = A x := by
    have h : ∃ y, keyPair y = keyPair x := ⟨x,rfl⟩
    exact (dite_eq_left h).trans (congrArg A (hinj h.choose_spec))
  let pack (a : TaggedFace X) : Packet κ :=
    ⟨c a.1 a.2,fun b => if a.1 = i then val (c a.1 a.2,b.val) else val (b.val,c a.1 a.2)⟩
  refine ⟨fun a => enc (pack a),fun x => ?_⟩
  simp only [de]
  unfold lookup
  split <;> simpa only [pack,tag,ite_true,ite_false,ne.symm] using read x

theorem traceMinimum {X : I → Type u} [Finite I] [Nontrivial I]
    (hk : ℵ₀ ≤ κ) (hx : ∀ i, #(X i) ≤ ℵ₀) : (faceSystem X).v κ = ↑(1 : Cardinal.{u}) := by
  obtain ⟨D,hD⟩ := oneDecoder hk hx
  apply (IU179.number_iff_system _).mp
  refine ⟨⟨PUnit.{u+1},fun _ => D,mk_punit,fun A => ⟨PUnit.unit,reads_iff.mp (hD A)⟩⟩,?_⟩
  intro J F cov
  obtain ⟨j,_⟩ := cov (fun _ => zeroColor hk)
  exact Cardinal.one_le_iff_ne_zero.mpr (mk_ne_zero_iff.mpr ⟨j⟩)

theorem noCountableBound (hk : ℵ₀ ≤ κ) (ht : θ ≤ ℵ₀) :
    ¬ IU179.FaceNumbers κ θ := by
  intro h
  obtain ⟨I,X,card,hx,num⟩ := h 2 le_rfl
  obtain ⟨_,_⟩ := IU179.faceInstances le_rfl card
  have e := traceMinimum hk (fun i => (hx i).trans ht)
  rw [(IU179.number_iff_system _).mp num] at e
  exact (cantor κ).not_ge ((WithTop.coe_injective e).le.trans (one_le_aleph0.trans hk))

variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}

/-- The ambient label and bound cardinals on a countable slice. -/
theorem Slice.countable (s : Slice G κ θ) (hm : M.Countable) :
    size M κ = ℵ₀ ∧ size M θ = ℵ₀ :=
  ⟨le_antisymm (indexSize _ hm) (s.infinite.trans s.le),
    le_antisymm (indexSize _ hm) s.infinite⟩

theorem Slice.obstruction (s : Slice G κ θ) (hm : M.Countable) :
    size M κ < 𝔠 ∧ ¬ CompletePower G ℵ₀ ∧ ¬ CompletePower G κ ∧
    ¬ IU179.FaceNumbers (size M κ) (size M θ) ∧ ¬ IU179.FaceNumbers 𝔠 (size M θ) := by
  have k := (s.countable hm).1
  have lt := k.trans_lt aleph0_lt_continuum
  refine ⟨lt,fun h => lt.ne (traceContinuum s.model s.conclusion h),fun h => ?_,
    noCountableBound (s.infinite.trans s.le) (indexSize _ hm),
    noCountableBound aleph0_le_continuum (indexSize _ hm)⟩
  have eq := tracePower s.model s.conclusion h
  rw [k,two_power_aleph0] at eq
  exact aleph0_lt_continuum.not_ge (eq.symm.le.trans (indexSize _ hm))

/-- The donor's internal lower bound coexists with an attained external
minimum of one on the very same traces and for every printed arity. -/
theorem Slice.splitMinima (s : Slice G κ θ) (hm : M.Countable) (n : ℕ) (hn : 2 ≤ n) :
    ∃ (I : Type u) (_ : Fintype I) (_ : Nontrivial I) (X : I → Type u),
      Fintype.card I = n ∧ InterpretedFaces G κ θ X ∧
      (faceSystem (Axes X M)).v (size M κ) = ↑(1 : Cardinal.{u}) ∧
      (faceSystem (Axes X M)).v 𝔠 = ↑(1 : Cardinal.{u}) := by
  obtain ⟨I,fi,nt,X,card,_,hf,hx⟩ := s.axes n hn
  have t (i : I) := (hx i).trans (indexSize _ hm)
  exact ⟨I,fi,nt,X,card,hf,traceMinimum (s.infinite.trans s.le) t,
    traceMinimum aleph0_le_continuum t⟩

theorem groundGap (h : Conclusion G κ θ) (hs : κ.IsStrongLimit)
    (hk : ℵ₀ < κ) : IU179.FaceNumbers κ θ ∧ 𝔠 < κ :=
  ⟨groundNumbers h, (two_power_aleph0.symm.trans_lt (hs.isStrongPrelimit hk))⟩

end IU1795
