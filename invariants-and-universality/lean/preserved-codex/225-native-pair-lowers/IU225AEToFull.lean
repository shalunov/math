import IU225Capital

open IU16410 IU823FO IU225 IU225.Avoid Classical
noncomputable section
namespace IU225.AEToFull
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4500

/-- Rebase every active dyadic term from the enumerated cover precision
to the original masked-budget common denominator. -/
theorem shift_cut {a B : N M} (k : N M) (h : a ≤ B) :
    cut (plus k B) a = plus k (IU863.rem B a) := by
  apply cancel (a := a)
  calc
    plus a (cut (plus k B) a) = plus (cut (plus k B) a) a := comm _ _
    _ = plus k B := IU863.rem_spec (ll h (leQ _ _))
    _ = plus k (plus (IU863.rem B a) a) := congrArg (plus k) (IU863.rem_spec h).symm
    _ = plus (plus k (IU863.rem B a)) a := (IU863.assoc _ _ _).symm
    _ = plus a (plus k (IU863.rem B a)) := comm _ _

theorem denominator (k B : N M) : cut (plus k B) k = B := by
  apply cancel (a := k)
  calc
    plus k (cut (plus k B) k) = plus (cut (plus k B) k) k := comm _ _
    _ = plus k B := IU863.rem_spec (leP _ _)

theorem numerators (lens : M.obj) (k B n : N M)
    (h : ∀ i, i < n → val M lens i ≤ B) :
    IU225.cost M.omega lens (plus k B) n = IU863.cost (val M lens) k n B := by
  apply D.ind (r := fun n => (∀ i, i < n → val M lens i ≤ B) →
    IU225.cost M.omega lens (plus k B) n = IU863.cost (val M lens) k n B)
    _ _ _ n h
  · unfold IU225.cost IU863.cost IU863.pow2 powTwo Has; fx
  · intro _
    rw [costZ,IU863.cost_zero (fnVal M lens)]
  · intro j ih b
    rw [costS,ite_eq_left (show Has M.omega j from j.ok),
      ih (fun i e => b i (ltS.mpr (Or.inr e))), IU863.cost_step (fnVal M lens),
      shift_cut k (b j (next j))]
    rfl

theorem length_bound (lens : M.obj) (n : N M) :
    ∃ B : N M, ∀ i, i < n → val M lens i ≤ B := by
  apply D.ind (r := fun n => ∃ B : N M, ∀ i, i < n → val M lens i ≤ B) _ _ _ n
  · fd
  · exact ⟨0,fun i e => (lt0 _ e).elim⟩
  · intro n ⟨B,e⟩
    rcases total (val M lens n) B with a|b
    · refine ⟨B,fun i hi => ?_⟩
      rcases ltS.mp hi with rfl|hi
      · exact a
      · exact e i hi
    · refine ⟨val M lens n,fun i hi => ?_⟩
      rcases ltS.mp hi with rfl|hi
      · exact IU823FO.refl _
      · exact ll (e i hi) (Or.inr b)

/-- The original same-model enumerated null cover gives the actual
IU225.Full cover, with every index active. No AD, measurability or
replacement by a different notion of "almost everywhere". -/
theorem ae_to_full {P : Real M → Prop} (u : IU863.AE P) : IU225.Full P := by
  intro k
  obtain ⟨l,b,hl,hb,c,q⟩ := u k
  obtain ⟨lens,rfl⟩ := hl.repr
  obtain ⟨bits,rfl⟩ := hb.repr
  let Q : N M → Prop := fun j => val M bits j ≠ 0
  have marked (j : N M) : Has (collect M Q) j ↔ Q j :=
    collect_spec (P := Q) (by unfold Q; fd) j
  refine ⟨M.omega,lens,collect M Q,?_,?_⟩
  · intro n
    obtain ⟨B,wide⟩ := length_bound lens n
    refine ⟨plus k B,leP _ _,fun i hi => ll (wide i hi) (leQ _ _),?_⟩
    rw [numerators lens k B n wide,denominator]
    exact c n B wide
  · intro r hr
    obtain ⟨i,read⟩ := q r hr
    refine ⟨i,i.ok,fun j hj => ?_⟩
    rw [marked]
    change M.mem j.v r.v ↔ val M bits (cp i j) ≠ 0
    have e := read j hj
    unfold IU823FO.bit at e
    by_cases rj : M.mem j.v r.v <;> by_cases bj : val M bits (cp i j) = 0 <;>
      simp [rj,bj,nz,Ne.symm nz] at e ⊢

end IU225.AEToFull
