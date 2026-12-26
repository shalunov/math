import IU1643DGround

namespace InvariantsUniversality.FixedMoving.Decoder
open Cardinal Order InvariantsUniversality.MissingColors Iteration FOL
noncomputable section
open scoped Classical Cardinal

def recAt (Z x n y : V) := ZFSet.pair x (ZFSet.pair n y) ∈ Z

def FamilyOf (R C Z : V) :=
  (∀ z ∈ Z, ∃ x ∈ C, ∃ n ∈ R, ∃ m ∈ R, z = ZFSet.pair x (ZFSet.pair n m)) ∧
  ∀ x ∈ C, ∀ n ∈ R, ∃ m ∈ R, recAt Z x n m ∧ ∀ k ∈ R, recAt Z x n k → k = m

/-- All families of reals indexed by C have one real eventually
dominating every row, using the order O on R for both comparisons. -/
def LargeB (W : Option V) (R C O : V) :=
  Every W fun Z => FamilyOf R C Z →
    SomeIn W fun Y => BMap R R Y ∧
      ∀ x ∈ C, ∃ t ∈ R, ∀ n ∈ R, ∀ m ∈ R, ∀ k ∈ R,
        ZFSet.pair t n ∈ O → recAt Z x n m → ZFSet.pair n k ∈ Y → ZFSet.pair m k ∈ O

section
open IUActualGroundForcing.Membership
local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => IUActualGroundForcing.Membership.both
local infixr:25 " ⟹ₘ " => implies

def sequences (r c f : Tm) : Fm :=
  (Ab f fun z => Eb c fun x => Eb r fun n => Eb r fun m => z ≐ₘ pack x (pack n m)) ∧ₘ
  Ab c fun x => Ab r fun n => Eb r fun m => pack x (pack n m) ∊ₘ f ∧ₘ
    Ab r fun k => pack x (pack n k) ∊ₘ f ⟹ₘ k ≐ₘ m

def majorant (r c o : Tm) : Fm :=
  IUActualGroundForcing.Membership.A fun z => sequences r c z ⟹ₘ
    E fun y => arrow r r y ∧ₘ
      Ab c fun x => Eb r fun t => Ab r fun n => Ab r fun m => Ab r fun k =>
        pack t n ∊ₘ o ⟹ₘ pack x (pack n m) ∊ₘ z ⟹ₘ pack n k ∊ₘ y ⟹ₘ pack m k ∊ₘ o

def boundFormula := majorant (bound 0) (bound 1) (bound 2) 3

set_option maxRecDepth 4096 in
theorem bound_scope : boundFormula.Scoped 3 = true := by decide

theorem bound_eval (W R C O : V) :
    boundFormula.eval W [O,C,R] ↔ LargeB (some W) R C O := Iff.rfl

theorem bound_ambient (R C O : V) :
    ambient [O,C,R] boundFormula ↔ LargeB none R C O := Iff.rfl
end

def natOrder := ZFSet.range fun a : {p : ℕ × ℕ // p.1 ≤ p.2} => num a.val.1 a.val.2

theorem num_order (n m : ℕ) : num n m ∈ natOrder ↔ n ≤ m := by
  simp only [natOrder,num,ZFSet.mem_range,ZFSet.pair_inj,(encode ℕ).injective.eq_iff]
  constructor
  · rintro ⟨⟨⟨x,y⟩,h⟩,a,b⟩
    change x = n at a
    change y = m at b
    subst n m
    exact h
  · exact fun h => ⟨⟨(n,m),h⟩,rfl,rfl⟩

def allRows (a : GCH) : A ≃ (ℕ → ℕ) :=
  (Cardinal.eq.mp (by
    rw [label_card,mk_arrow,mk_nat,lift_id,aleph0_power_aleph0,← two_power_aleph0,
      a _ le_rfl,succ_aleph0])).some

def allGraphs (a : GCH) := ZFSet.range fun t : A × ℕ => key t.1 t.2 (allRows a t.1 t.2)

theorem rec_all (a : GCH) (x : A) (n m : ℕ) :
    recAt (allGraphs a) (encode A x) (encode ℕ n) (encode ℕ m) ↔ allRows a x n = m := by
  simp [recAt,allGraphs,key,ZFSet.mem_range,ZFSet.pair_inj,(encode A).injective.eq_iff,
    (encode ℕ).injective.eq_iff]

theorem all_family (a : GCH) : FamilyOf (imageV ℕ) (imageV A) (allGraphs a) := by
  constructor
  · intro z hz
    obtain ⟨⟨x,n⟩,rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨_,ZFSet.mem_range_self x,_,ZFSet.mem_range_self n,_,
      ZFSet.mem_range_self (allRows a x n),rfl⟩
  · intro u hu v hv
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hu
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hv
    refine ⟨_,ZFSet.mem_range_self (allRows a x n),(rec_all ..).mpr rfl,?_⟩
    intro k hk e
    obtain ⟨m,rfl⟩ := ZFSet.mem_range.mp hk
    exact congrArg _ ((rec_all ..).mp e).symm

theorem ambient_not_large (a : GCH) : ¬ LargeB none (imageV ℕ) (imageV A) natOrder := by
  intro h
  obtain ⟨Y,mY,b⟩ := h _ (all_family a)
  obtain ⟨v,rfl⟩ := read_fn (i := encode ℕ) (j := encode ℕ) mY
  obtain ⟨x,hx⟩ := (allRows a).surjective (fun n => v n + 1)
  obtain ⟨t,ht,w⟩ := b _ (ZFSet.mem_range_self x)
  obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp ht
  have u := w _ (ZFSet.mem_range_self n) _ (ZFSet.mem_range_self (v n + 1)) _
    (ZFSet.mem_range_self (v n)) ((num_order ..).mpr le_rfl)
    ((rec_all ..).mpr (congrFun hx n)) ((write_mem ..).mpr rfl)
  exact (Nat.not_succ_le_self (v n)) ((num_order ..).mp u)

variable {D : Book} {M : Set V} {G : Set P}

theorem ground_not_large (a : GCH) (g : Ground D M G) (r : imageV ℕ ∈ M)
    (c : imageV A ∈ M) (o : natOrder ∈ M) :
    ¬ LargeB (some (world g)) (rows M) (cols M) (πM M natOrder) := by
  have t := transfer g boundFormula (l := [natOrder,imageV A,imageV ℕ]) (by simp [elem,o,c,r])
  simp only [List.map_cons,List.map_nil,bound_eval,bound_ambient] at t
  exact fun h => ambient_not_large a (t.mp h)

end
end InvariantsUniversality.FixedMoving.Decoder
