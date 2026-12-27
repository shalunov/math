import GroundProduct1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet
universe u
variable {M : ZFSet.{u}}

open MixedBV.Ground MixedBV.Ground.Relative
def number (n : ℕ) : ZFSet.{u} := ZFSet.mk (PSet.ofNat n)

theorem number_mem (n : ℕ) : number.{u} n ∈ omega :=
  ⟨⟨n⟩,PSet.Equiv.rfl⟩

theorem next_number (n : ℕ) : number.{u} (n+1) = insert (number n) (number n) := rfl

theorem number_injective : Function.Injective number.{u} := by
  intro n m e
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m =>
      have h := mem_insert (number.{u} m) (number m)
      rw [← next_number,← e] at h
      exact (notMem_empty _ h).elim
  | succ n ih =>
    cases m with
    | zero =>
      have h := mem_insert (number.{u} n) (number n)
      rw [← next_number,e] at h
      exact (notMem_empty _ h).elim
    | succ m => exact congrArg Nat.succ (ih (step_inj e))

theorem finite_member {x : ZFSet.{u}} (h : x ∈ omega) :
    (x : Set ZFSet.{u}).Finite := by
  obtain ⟨n,e⟩ : ∃ n, x = number n := by
    induction x using Quotient.inductionOn with
    | _ x =>
      obtain ⟨⟨n⟩,e⟩ := h
      exact ⟨n,ZFSet.sound e⟩
  subst x
  induction n with
  | zero => exact (show ((∅ : ZFSet.{u}) : Set ZFSet.{u}).Finite from by simp)
  | succ n ih =>
    rw [next_number,coe_insert]
    exact (ih (number_mem _)).insert _

theorem finite_domain {d : ZFSet.{u}} (hs : Small M omega d) :
    (d : Set ZFSet.{u}).Finite := by
  obtain ⟨i,hi,f,_,hf⟩ := hs
  have get (x : ↥d) : ∃ y : ↥i, pair x.val y.val ∈ f := by
    obtain ⟨y,hy,_⟩ := hf.1.2 _ x.property
    exact ⟨⟨y,(pair_mem_prod.mp (hf.1.1 hy)).2⟩,hy⟩
  choose e he using get
  have inj : Function.Injective e := by
    intro x y h
    have t := he x
    rw [h] at t
    exact Subtype.ext (hf.2 _ _ _ t (he y))
  have : Finite ↥i := (finite_member hi).to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_injective e inj)

variable {P : InternalForcing M} {k : ZFSet.{u}}
    (h : IsCohen M (prod k omega) omega P)

include h in
theorem IsCohen.fresh (p : P.Conditions) (a b : ZFSet.{u}) :
    ∃ n ∈ omega, (∀ v, pair (pair a n) v ∉ p.val) ∧
      (∀ v, pair (pair b n) v ∉ p.val) := by
  obtain ⟨_,d,_,_,hs,hf⟩ := (h.cond _).mp p.property
  have avoid (x : ZFSet.{u}) :
      Set.Finite ((fun n : ℕ => pair x (number n)) ⁻¹' (d : Set ZFSet.{u})) :=
    Set.Finite.preimage (fun _ _ _ _ e => number_injective (pair_inj.mp e).2) (finite_domain hs)
  obtain ⟨n,_,hn⟩ := Set.infinite_univ.exists_notMem_finite ((avoid a).union (avoid b))
  exact ⟨_,number_mem n,fun _ hy => hn (.inl (pair_mem_prod.mp (hf.1 hy)).1),
    fun _ hy => hn (.inr (pair_mem_prod.mp (hf.1 hy)).1)⟩

def Different (a b p : ZFSet.{u}) := ∃ n ∈ omega,
    pair (pair a n) ∅ ∈ p ∧ pair (pair b n) one ∈ p

def different_test (U : Space M) {A : Type (u+1)} {e : Env M A}
    {a b p z o w : A → ZFSet.{u}} (ha : Slot e a) (hb : Slot e b) (hp : Slot e p)
    (hz : Slot e z) (ho : Slot e o) (hw : Slot e w) :
    Test e (fun v => ∃ n ∈ w v, pair (pair (a v) n) (z v) ∈ p v ∧
      pair (pair (b v) n) (o v) ∈ p v) := by
  apply (Test.someIn U hw (Test.ex (Test.ex
    ((Test.pairIs U ha.up.up.up Slot.new.up.up Slot.new.up).and
    ((Test.pairIs U hb.up.up.up Slot.new.up.up Slot.new).and
    ((Test.edge U Slot.new.up hz.up.up.up hp.up.up.up).and
      (Test.edge U Slot.new ho.up.up.up hp.up.up.up))))))).iff_of
  intro v hv
  refine exists_congr fun n => and_congr_right fun hn => ?_
  have hm := U.down (hw.inside hv) hn
  constructor
  · rintro ⟨x,_,y,_,hx,hy,k⟩
    dsimp only at hx hy k
    rwa [hx,hy] at k
  exact fun k => ⟨pair (a v) n,U.pairing (ha.inside hv) hm,pair (b v) n,U.pairing (hb.inside hv) hm,rfl,rfl,k⟩

theorem omega_closed : ClosedSucc omega.{u} := ⟨omega_zero,fun _ hk => omega_succ hk⟩

include h in
theorem IsCohen.separates (B : GroundZF M) (hw : omega ∈ M) (hk : k ∈ M)
    {G : Set P.Conditions} (g : Generic P G) {a b} (ha : a ∈ k) (hb : b ∈ k) (hne : a ≠ b) :
    ∃ p ∈ G, Different a b p.val := by
  let U := ground_space P B
  have hz := U.down hw omega_zero
  have ho : one.{u} ∈ M := singleton_in U hz
  have dig : digits.{u} ∈ M := U.double hz ho
  have hv := (((two ho hw).cons hz).cons (U.down hk hb)).cons (U.down hk ha)
  have de : Test (root M (push a (push b (push ∅ (push one (fun _ => omega)))))) (Different a b) :=
    different_test U (parameter hv 0) (parameter hv 1) input (parameter hv 2)
      (parameter hv 3) (parameter hv 4)
  obtain ⟨D,hD,hd⟩ := select U P.carrier_mem hv de
  obtain ⟨p,hp,hp'⟩ := g.meets hD (fun t ht => ((hd t).mp ht).1) (by
    intro p
    obtain ⟨n,hn,hna,hnb⟩ := h.fresh p a b
    obtain ⟨q,hq,eq⟩ := IsCohen.add B h hw omega_closed (U.prod hk hw) dig p
      (pair_mem_prod.mpr ⟨ha,hn⟩) zero_digit hna
    have e (v) : pair (pair b n) v ∉ q.val := by
      rw [eq,mem_insert_iff]
      exact fun hu => hu.elim (fun hy => hne (pair_inj.mp (pair_inj.mp hy).1).1.symm) (hnb v)
    obtain ⟨r,hr,er⟩ := IsCohen.add B h hw omega_closed (U.prod hk hw) dig q
      (pair_mem_prod.mpr ⟨hb,hn⟩) one_digit e
    refine ⟨r,P.trans (p := r) (q := q) (r := p) hr hq,(hd _).mpr ⟨r.property,n,hn,?_⟩⟩
    rw [er,eq]
    exact ⟨mem_insert_of_mem _ (mem_insert _ _),mem_insert _ _⟩)
  exact ⟨_,hp,((hd _).mp hp').2⟩

end IU1634.Internal
