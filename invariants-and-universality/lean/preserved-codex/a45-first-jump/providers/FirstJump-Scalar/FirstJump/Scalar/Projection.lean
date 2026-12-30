import FirstJump.Scalar.Certificate
open Set MeasureTheory
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.JPCube (fairHaar)
open RR.Enum
open scoped Classical ENNReal
namespace FirstJump.Scalar
noncomputable section
variable {r x m : Tape} {P : ℕ → ℕ → Tape → Prop}

/-- The same compact projection computes the two directions of the graph. -/
def relation (rev : Bool) (r w m : Tape) := if rev then Rel r m w else Rel r w m
def sep (rev : Bool) (r w m : Tape) := if rev then apart r m w else apart r w m
def inside (rev : Bool) (r : Tape) (U : Set Tape) :=
  {m | ∀ w, relation rev r w m → w ∈ U}

theorem sep_exact (rev : Bool) (r w m : Tape) :
    ¬relation rev r w m ↔ ∃ n, sep rev r w m n := by
  cases rev <;> simp only [relation,sep,ite_true,Bool.false_eq_true,ite_false,apart_exact]

theorem sep_prefix (rev : Bool) {r r' w w' m m' : Tape} {n : ℕ}
    (hr : ∀ i < 2*n, r i = r' i) (hw : ∀ i < n, w i = w' i)
    (hm : ∀ i < n, m i = m' i) : sep rev r w m n ↔ sep rev r' w' m' n := by
  cases rev
  · exact apart_prefix hr hw hm
  · exact apart_prefix hr hm hw

theorem sep_check (rev : Bool) (hr : ActualTuringLe r x) {b m n : ℕ → ℕ}
    (hb : ActualTotalRecursiveIn (tapeOracle x) b)
    (hm : ActualTotalRecursiveIn (tapeOracle x) m)
    (hn : ActualTotalRecursiveIn (tapeOracle x) n) :
    Check (tapeOracle x) (fun i => sep rev r (b i).testBit (m i).testBit (n i)) := by
  cases rev
  · exact apart_check hr hb hm hn
  · exact apart_check hr hm hb hn

/-- Every length-N input cylinder has a finite witness of exclusion or membership. -/
def cover (rev : Bool) (r : Tape) (P : ℕ → ℕ → Tape → Prop) (k N : ℕ) (m : Tape) :=
  ∀ a < 2^N, ∃ n < N, sep rev r a.testBit m n ∨ P k n a.testBit

theorem cover_witnesses (rev : Bool) (hr : ActualTuringLe r x) (hp : Witnesses x P) :
    Witnesses x (cover rev r P) := by
  constructor
  · intro k N u v huv h a ha
    obtain ⟨n,hn,e⟩ := h a ha
    exact ⟨n,hn,e.imp_left ((sep_prefix rev (fun _ _ => rfl) (fun _ _ => rfl)
      (fun i hi => huv i (hi.trans hn))).mp)⟩
  intro k N m hk hN hm
  unfold cover
  apply semi_all (twoPow hN)
  apply semi_ex
  apply Semi.and (semi_check (Check.lt .right (hN.comp (projL .left))))
  exact (semi_check (sep_check rev hr (projR .left) (hm.comp (projL .left)) .right)).or
    (hp.2 (hk.comp (projL .left)) .right (projR .left))

theorem cover_exact (rev : Bool) (r : Tape) (hp : Witnesses x P) (k : ℕ) :
    {m | ∃ N, cover rev r P k N m} = inside rev r {w | ∃ n, P k n w} := by
  ext m
  let V (N : ℕ) := {w | ∃ n < N, sep rev r w m n ∨ P k n w}
  have rd (N : ℕ) : Reads N (V N) := by
    rintro w z hw ⟨n,hn,he⟩
    have heq : ∀ i < n, w i = z i := fun i hi => hw i (hi.trans hn)
    exact ⟨n,hn,he.imp
      ((sep_prefix rev (fun _ _ => rfl) heq (fun _ _ => rfl)).mp) (hp.1 _ _ w z heq)⟩
  constructor
  · rintro ⟨N,hN⟩ w h
    obtain ⟨a,ha,e⟩ := bit_cover w N
    obtain ⟨n,_,u⟩ := rd N _ _ e (hN a ha)
    exact ⟨n,u.resolve_left (fun t => ((sep_exact rev r w m).mpr ⟨n,t⟩) h)⟩
  intro h
  have op (N : ℕ) : IsOpen (V N) := by
    rw [isOpen_iff_forall_mem_open]
    intro w hw
    exact ⟨PiNat.cylinder w N,fun z hz => rd N w z
      (fun i hi => (PiNat.mem_cylinder_iff.mp hz i hi).symm) hw,
      PiNat.isOpen_cylinder _ _ _,PiNat.self_mem_cylinder _ _⟩
  have cov : (univ : Set Tape) ⊆ ⋃ N, V N := by
    intro w _
    apply mem_iUnion.mpr
    by_cases hm : relation rev r w m
    · obtain ⟨n,hn⟩ := h w hm
      exact ⟨n+1,n,lt_add_one _,Or.inr hn⟩
    obtain ⟨n,hn⟩ := (sep_exact rev r w m).mp hm
    exact ⟨n+1,n,lt_add_one _,Or.inl hn⟩
  have mono : Monotone V := by
    rintro i j le w ⟨n,hn,e⟩
    exact ⟨n,hn.trans_le le,e⟩
  obtain ⟨N,hN⟩ := isCompact_univ.elim_directed_cover V op cov mono.directed_le
  exact ⟨N,fun a _ => hN (mem_univ a.testBit)⟩

theorem inside_enumerates (rev : Bool) (hr : ActualTuringLe r x) {U : ℕ → Set Tape}
    (hU : Enumerates x U) : Enumerates x (fun k => inside rev r (U k)) := by
  obtain ⟨f,hf,e⟩ := hU
  obtain ⟨P,hp,he⟩ := oracle_witnesses f hf
  obtain ⟨g,hg,eg⟩ := enumerate_reads (cover_witnesses rev hr hp)
  exact ⟨g,hg,fun k => by
    rw [eg]
    dsimp only
    rw [cover_exact rev r hp,← e k,show oracleEnumeratedLevel f k = {w | ∃ n, P k n w}
      from Set.ext (he k)]⟩

theorem allIn_enumerates (hr : ActualTuringLe r x) {U : ℕ → Set Tape}
    (hU : Enumerates x U) : Enumerates x (fun k => allIn r (U k)) :=
  inside_enumerates false hr hU

theorem pullback_enumerates (hr : ActualTuringLe r x) {K : ℕ → Set Tape}
    (hK : Enumerates x (fun k => (K k)ᶜ)) :
    Enumerates x (fun k => (pullback r (K k))ᶜ) := by
  have e : (fun k => (pullback r (K k))ᶜ) = fun k => inside true r ((K k)ᶜ) := by
    funext k
    ext w
    simp [pullback,inside,relation]
    exact forall_congr' fun _ => ⟨fun h a b => h b a,fun h a b => h b a⟩
  rw [e]
  exact inside_enumerates true hr hK

theorem allIn_test_mass (r x : Tape) (k : ℕ) :
    fairHaar (allIn r (RR.Universal.level x (k+1))) ≤ fairTestBudget k := by
  refine (allIn_mass _ _).trans ((mul_le_mul_right (RR.Universal.level_mass _ _) _).trans ?_)
  unfold fairTestBudget
  rw [pow_succ',← mul_assoc]
  apply mul_le_of_le_one_left'
  have h : ENNReal.ofReal (5/4) ≤ 2 := by
    exact (ENNReal.ofReal_le_ofReal (by norm_num : (5:ℝ)/4 ≤ 2)).trans_eq (ENNReal.ofReal_ofNat _)
  exact (mul_le_mul_left h _).trans_eq (ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

theorem random_preimage (hr : ActualTuringLe r x) (hm : MartinLofRelative x m) :
    ∃ w, Rel r w m ∧ MartinLofRelative x w := by
  have u : Enumerates x (fun k => RR.Universal.level x (k+1)) := by
    obtain ⟨f,hf,e⟩ := enumerate_reads (P:=fun k n y => universalCell x (k+1) n y)
      ⟨fun _ _ => (universal_witnesses x).1 _ _,
       fun hk hn ha => (universal_witnesses x).2 (hk.sum (.const 1)) hn ha⟩
    refine ⟨f,hf,fun k => ?_⟩
    rw [e]
    ext y
    simp only [mem_ofPred_eq,universalCell,RR.Universal.level,RR.Universal.component,mem_iUnion]
    exact exists_comm
  obtain ⟨f,hf,e⟩ := allIn_enumerates hr u
  obtain ⟨k,hk⟩ := hm f hf (fun k => by rw [e]; exact allIn_test_mass r x k)
  rw [e] at hk
  change ¬∀ w, Rel r w m → w ∈ RR.Universal.level x (k+1) at hk
  push Not at hk
  obtain ⟨w,h,e⟩ := hk
  exact ⟨w,h,RR.Universal.avoid e⟩

end
end FirstJump.Scalar
