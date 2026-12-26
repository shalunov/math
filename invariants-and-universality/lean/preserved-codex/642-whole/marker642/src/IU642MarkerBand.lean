import IU642MarkerOrder

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}

theorem inRange {P : N M → Prop} {l r : N M} (h : l ≤ r)
    (d : D (base M) (fun z => P (asN M z))) (b : P l)
    (step : ∀ i, l ≤ i → i < r → P i → P (S i)) : P r := by
  apply D.ind (r:=fun i => l ≤ i → i ≤ r → P i) _ _ _ r h (refl _)
  · exact ((Num.const _).le (Num.norm (V.root _))).imp
      (((Num.norm (V.root _)).le (Num.const _)).imp d)
  · intro w _
    rwa [← anti w (zle _)]
  intro i ih w e
  rcases w with q|q
  · rwa [← q]
  exact step i (ltS.mp q) (Sle.mp e) (ih (ltS.mp q) (le_of_lt (Sle.mp e)))

theorem bandSucc (a b : Real M) (l i : N M) :
    band a b l (S i) =
      band a b l i * S i + if i < l then 0 else delta a b i :=
  iter_succ _ (bandStep a b l) i

theorem bandInit (a b : Real M) (l : N M) : band a b l l = 0 := by
  apply inRange (zle l) (P:=fun i => band a b l i = 0)
  · mdef
  · exact iter_zero _ (bandStep a b l)
  intro i _ il ih
  rw [bandSucc,ite_eq_left il,ih,zero_mul,add_zero]

theorem bandSplit (a b : Real M) {l r : N M} (h : l ≤ r) :
    num a b r * fac l = num a b l * fac r + band a b l r * fac l := by
  apply inRange h (P:=fun i =>
    num a b i * fac l = num a b l * fac i + band a b l i * fac l)
  · mdef
  · rw [bandInit,zero_mul,add_zero]
  intro i il _ hi
  rw [numStep,bandSucc,ite_eq_right (nlt il),facS]
  calc
    _ = num a b i * fac l * S i + delta a b i * fac l := by ring
    _ = _ := by rw [hi]; ring

theorem bandAgree (a b c d : Real M) {l r : N M} (h : l ≤ r)
    (e : ∀ i, l ≤ i → i < r → (bit a i = bit b i ↔ bit c i = bit d i)) :
    band a b l r = band c d l r := by
  apply inRange h (P:=fun i => band a b l i = band c d l i)
  · mdef
  · rw [bandInit,bandInit]
  intro i il u hi
  rw [bandSucc,bandSucc,hi]
  simp only [delta,e i il u]

theorem bandZero (a b : Real M) {l r : N M} (h : l ≤ r)
    (e : ∀ i, l ≤ i → i < r → bit a i = bit b i) : band a b l r = 0 := by
  apply inRange h (P:=fun i => band a b l i = 0)
  · mdef
  · exact bandInit a b l
  intro i il u hi
  simp only [bandSucc,hi,delta,e i il u,ite_true,ite_self,zero_mul,add_zero]

def blank (M : Model.{u}) : Real M := ⟨M.empty,fun z h => (M.empty_spec z h).elim⟩
def fullTape (M : Model.{u}) : Real M := ⟨M.omega,fun _ h => h⟩
theorem bitsApart (i : N M) : bit (blank M) i ≠ bit (fullTape M) i := by
  simp [bit,blank,fullTape,M.empty_spec,i.ok,Ne.symm nz]

def mass (l r : N M) := band (blank M) (fullTape M) l r
theorem dmass (a : Num A i) (b : Num A j) : Num A (fun z => mass (i z) (j z)) :=
  dband (RV.const _) (RV.const _) a b
theorem massInit (l : N M) : mass l l = 0 := bandInit _ _ _
theorem massSucc {l i : N M} (h : l ≤ i) :
    mass l (S i) = mass l i * S i + fac i := by
  rw [mass,bandSucc,ite_eq_right (nlt h),delta,ite_eq_right (bitsApart i)]
  rfl

theorem massSplit {l k r : N M} (u : l ≤ k) (h : k ≤ r) :
    mass l r * fac k = mass l k * fac r + mass k r * fac k := by
  apply inRange h (P:=fun i =>
    mass l i * fac k = mass l k * fac i + mass k i * fac k)
  · unfold mass; mdef
  · rw [massInit,zero_mul,add_zero]
  intro i ik _ hi
  rw [massSucc (ll u ik),massSucc ik,facS]
  calc
    _ = mass l i * fac k * S i + fac i * fac k := by ring
    _ = _ := by rw [hi]; ring

theorem massDouble {l : N M} (hl : 0 < l) :
    fac (l+l) ≤ mass l (l+l) * 2 := by
  have u : l ≤ l+l := leP _ _
  let R := l+l
  have h : fac R * R ≤ mass l R * R + fac R * l := by
    apply inRange u (P:=fun i => fac i * i ≤ mass l i * R + fac i * l)
    · unfold mass; mdef
    · rw [massInit,zero_mul,zero_add]
    intro i h k ih
    rw [facS,massSucc h]
    calc
      _ = fac i * i * S i + fac i * S i := by rw [← addOne]; ring
      _ ≤ (mass l i * R + fac i * l) * S i + fac i * R :=
        add_le_add (mulMono ih _) (mul_le_mul_of_nonneg_left (Sle.mpr k) (zle _))
      _ = _ := by ring
  apply (mul_le_mul_iff_left₀ hl).mp
  apply (add_le_add_iff_left (fac R * l)).mp
  calc
    _ = fac R * R := by dsimp [R]; ring
    _ ≤ _ := h
    _ = _ := by dsimp [R]; ring

theorem massEnough {l : N M} (hl : 0 < l) : ∃ r, l ≤ r ∧ fac r ≤ mass l r := by
  let k := l+l
  let r := k+k
  have lk : l ≤ k := leP _ _
  have kr : k ≤ r := leP _ _
  have h := massDouble hl
  have w := massDouble (tll hl lk)
  refine ⟨r,ll lk kr,?_⟩
  apply (mul_le_mul_iff_left₀ (facPos k)).mp
  apply (mul_le_mul_iff_left₀ (show (0:N M) < 2 by rw [twoDef,addOne]; exact sPos _)).mp
  calc
    _ = fac k * fac r + fac r * fac k := by ring
    _ ≤ mass l k * 2 * fac r + mass k r * 2 * fac k := add_le_add (mulMono h _) (mulMono w _)
    _ = _ := by rw [massSplit lk kr]; ring

theorem powStep (i : N M) : pow2 (S i) = pow2 i + pow2 i :=
  iter_succ _ (s:=fun _ z => plus z z) (fun _ z => z.add z) i
theorem dpow (a : Num A i) : Num A (fun z => pow2 (i z)) :=
  Num.iter (s:=fun _ _ z => plus z z) (Num.const _) a (by fd)
theorem powGt (n : N M) : n < pow2 n := by
  apply D.ind (r:=fun i => i < pow2 i) _ _ _ n
  · exact (Num.norm (V.root _)).lt (dpow (Num.norm (V.root _)))
  · have e : pow2 (0:N M) = 1 :=
      iter_zero _ (s:=fun _ z => plus z z) (fun _ z => z.add z)
    rw [e]; exact one_pos
  intro i ih
  rw [powStep]
  exact llt (Sle.mpr ih) (by simpa using (llt (zle i) ih))

def markerStart (n d : N M) := d + pow2 (S (S (S n)))
def Cross (n l r : N M) := l ≤ r ∧ fac r ≤ mass l r * S n
def crossing (n l : N M) := least (Cross n l)

theorem dstart (a : Num A i) (b : Num A j) :
    Num A (fun z => markerStart (i z) (j z)) := b.add (dpow a.s.s.s)
theorem dcross (a : Num A i) (b : Num A j) (c : Num A k) :
    D A (fun z => Cross (i z) (j z) (k z)) :=
  (b.le c).and ((dfac c).le (dmul (dmass b c) a.s))
theorem dcrossing (a : Num A i) (b : Num A j) :
    Num A (fun z => crossing (i z) (j z)) := by
  apply Num.pick (r:=fun z => First (Cross (i z) (j z)))
  have m := Num.norm (V.last A)
  have n := Num.norm (V.last A.up)
  exact (dcross a.up b.up m).and
    (D.allN (r:=fun (z : Γ × M.obj) k => k < asN M z.2 → ¬ Cross (i z.1) (j z.1) k)
      ((n.lt m.up).imp (dcross a.up.up b.up.up n).neg))

theorem crossing_spec (n d : N M) :
    let l := markerStart n d
    let r := crossing n l
    d ≤ l ∧ l < r ∧ fac r ≤ mass l r * S n ∧
    mass l r * S n < fac r * 2 ∧
    mass l r * S n * pow2 (S (S (S n))) <
      fac r * pow2 (S (S (S n))) + fac r * S n := by
  intro l r
  let q := pow2 (S (S (S n)))
  have ql : q ≤ l := leQ _ _
  have kl : S n ≤ l := ll (le_of_lt (next _))
    (ll (le_of_lt (next _)) (ll (le_of_lt (powGt _)) ql))
  have pl := tll (sPos _) kl
  obtain ⟨b,k,w⟩ := massEnough pl
  have c : First (Cross n l) r := least_spec (P:=Cross n l)
    (dcross (Num.const _) (Num.const _) (Num.norm (V.root _)))
    ⟨b,k,ll w (by rw [← addOne,mul_add,mul_one]; exact leQ _ _)⟩
  have t : l < r := by
    rcases c.1.1 with e|e
    · have z := c.1.2
      rw [← e,massInit,zero_mul] at z
      exact (nlt z (facPos _)).elim
    exact e
  refine ⟨leP _ _,t,c.1.2,?_⟩
  suffices ∀ i, r = S i →
      mass l (S i) * S n < fac (S i) * 2 ∧
      mass l (S i) * S n * q < fac (S i) * q + fac (S i) * S n by
    rcases casesN r with e|⟨i,e⟩
    · exact (lt0 _ (e ▸ t)).elim
    · rw [e]; exact this i e
  intro i e
  have li := ltS.mp (show l < S i by rwa [← e])
  have k' : mass l i * S n < fac i := by
    exact lt_of_not_ge fun u => c.2 i (e.symm ▸ next i) ⟨li,u⟩
  have v : mass l (S i) * S n < fac (S i) + fac i * S n := by
    rw [massSucc li,facS,add_mul,mul_right_comm]
    exact add_lt_add_left (mul_lt_mul_of_pos_right k' (sPos _)) _
  constructor
  · apply tll v
    rw [mul_two,facS]
    exact monoR _ (mul_le_mul_of_nonneg_left (ll kl (ll li (le_of_lt (next _)))) (zle _))
  apply tll (mul_lt_mul_of_pos_right v (llt (zle _) (powGt _)))
  rw [add_mul,facS,mul_right_comm (fac i) (S n)]
  exact monoR _ (mulMono (mul_le_mul_of_nonneg_left (ll ql (ll li (le_of_lt (next _)))) (zle _)) _)
end IU823FO.CM642
