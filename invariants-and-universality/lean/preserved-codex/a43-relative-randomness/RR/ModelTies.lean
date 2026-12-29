import RR.ModelCharts

/-! Two different base-four addresses separate at their first different
digit. Every undecided comparison therefore costs at most one singleton.
The sparse test pays for all such addresses simultaneously. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Chart
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} {i : Γ → N M}
variable {B r s : Real M} {k n m t : N M}

def Tied (B : Real M) (k : N M) (r : Real M) :=
  ∀ n, ¬Sees B k 0 r n ∧ ¬Sees B k 1 r n

theorem tiedD (B : Real M) (a : Num A i) (v : RV A x) :
    D A (fun z => Tied B (i z) (x z)) := by
  apply D.allN
  let n := Num.norm (V.last A)
  exact (seesD B a.up 0 v.up n).neg.and (seesD B a.up 1 v.up n).neg

theorem exclusive (c : Coordinates B) (u : Sees B k 1 r n) (v : Sees B k 0 r m) : False := by
  have a := sees_yes.mp (persists c (leP n m) u)
  have b := sees_no.mp (persists c (leQ n m) v)
  exact c.separate _ _ _ (c.low _ _ _ _ (.inr (next _)) a) b

theorem reveal (c : Coordinates B) (r : Real M) (i : N M) :
    bit B i = 1 ↔ ∃ j n, Sees B (cp i j) 1 r n := by
  constructor
  · intro h
    obtain ⟨n,v⟩ := c.margin i h
    refine ⟨n,0,sees_yes.mpr ?_⟩
    rw [lo_cp,hi_cp,ev0,p0,path,iter_zero _ (advanceDef _)]
    exact v
  rintro ⟨j,n,h⟩
  have t := sees_yes.mp h
  rw [lo_cp] at t
  exact (c.origin _ _).mp (c.low _ _ _ _ (zle _) t)

theorem divided (c : Coordinates B) (u : Tied B k r) (v : Tied B k s) (l : Agree r s n)
    (x : bit r n = 0) (y : bit s n ≠ 0) : False := by
  have a : S (path r (S n)) < path s (S n) := by
    have r₁ : path r (S n) = advance r n (path r n) := iter_succ _ (advanceDef r) _
    have s₁ : path s (S n) = advance s n (path s n) := iter_succ _ (advanceDef s) _
    rw [r₁,s₁,advance,advance,ite_eq_left x,ite_eq_right y,path_local l]
    exact trans (next _) (next _)
  rcases c.locate (lo k) _ _ (plus (hi k) (ev (S n))) a with h|h
  · exact (u _).2 (sees_yes.mpr h)
  exact (v _).1 (sees_no.mpr h)

theorem tie_unique (c : Coordinates B) (u : Tied B k r) (v : Tied B k s) : r = s := by
  apply Real.by_bit
  intro i
  apply Classical.byContradiction
  intro z
  obtain ⟨n,h,g⟩ := IU823FO.Machine.least (P:=fun i => bit r i ≠ bit s i)
    (((bitD (RV.const r) (Num.norm (V.root M))).eq
      (bitD (RV.const s) (Num.norm (V.root M)))).neg) ⟨_,z⟩
  have l : Agree r s n := fun i t => not_not.mp (g _ t)
  by_cases a : bit r n = 0
  · exact divided c u v l a (fun e => h (a.trans e.symm))
  by_cases b : bit s n = 0
  · exact divided c v u (fun i t => (l i t).symm) b a
  exact h (by rw [← bit_bool r,← bit_bool s,IU823FO.bool,IU823FO.bool,ite_eq_right a,ite_eq_right b])

theorem avoid_ties (c : Coordinates B) :
    ∃ L, Small L ∧ ∀ x, ¬AllOpen L x → ∀ k, (∃ n, Sees B k 0 x n) ∨ ∃ n, Sees B k 1 x n := by
  let length := fun j k : N M => S (S (plus j k))
  let P := fun j w => ∃ k, ∃ x, Tied B k x ∧ w = Cyl x (length j k)
  obtain ⟨L,h⟩ := mark_set P (by
    apply D.exN
    apply D.exR
    let x := RV.view (V.last (base M).up)
    let i := (Num.norm (V.root M)).up.up
    let k := (Num.norm (V.last (base M))).up
    exact (tiedD B k x).and (i.hi.eq (cylD x (i.lo.add k).s.s)))
  have g : Sparse L := by
    constructor
    · intro j w e
      obtain ⟨k,x,_,rfl⟩ := (h _ _).mp e
      rw [Cyl,lo_tab]
      exact ltS.mpr (monoS (leP _ _))
    intro j w v a b d
    obtain ⟨k,x,u,rfl⟩ := (h _ _).mp a
    obtain ⟨i,y,t,rfl⟩ := (h _ _).mp b
    rw [Cyl,Cyl,lo_tab,lo_tab] at d
    have e : k = i := cancel (injS (injS d))
    subst i
    rw [tie_unique c u t]
  refine ⟨L,(small_iff _).mpr ?_,?_⟩
  · intro j n
    have w := g.budget j n
    rw [stretch_s] at w
    exact ll (leP _ _) w
  intro x v k
  apply Classical.byContradiction
  intro bad
  have z : Tied B k x := fun i => ⟨fun a => bad (.inl ⟨i,a⟩),fun a => bad (.inr ⟨i,a⟩)⟩
  exact v (fun j => ⟨_,(h _ _).mpr ⟨k,x,z,rfl⟩,own _ _⟩)

end RR.Internal.Chart
