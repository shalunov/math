import DGNativeMultiBudget
import DGNativeProtectedReflect
namespace ToralAbC.Nested.Descent.Shift.Paired.Native
open Symbolic Branch Decoration
open Nested.DualGauge Nested.Variable
open scoped Classical
noncomputable section
variable (T : Trees) (e : Tolerances)
local notation "q" => widthAt T e
local notation "L" => Nested.DualGauge.copies T e

def reflectedPairAt (n : Nat) (x y : Tape Letter) (j k : Row T n) (i : Fin (q n)) : Prop :=
  Paired.triple x (-(i.val:ℤ)) (twisted T e n j) (q n) ∧
  Paired.triple y (-(i.rev.val:ℤ)) (twisted T e n k) (q n)

theorem reflectedPairAt_decode (n : Nat) (x y : Tape Letter) (j k : Row T (n+2))
    (i : Fin (q (n+2))) (h : reflectedPairAt T e (n+2) x y j k i) :
    decodeCenter T e n x = some (-(i.val:ℤ),j) ∧
      decodeCenter T e n y = some (-(i.rev.val:ℤ),k) := by
  refine ⟨(decodeCenter_some T e n x _).mpr ⟨by omega,?_,h.1⟩,
    (decodeCenter_some T e n y _).mpr ⟨by omega,?_,h.2⟩⟩
  · have hi := i.isLt
    change 0 < -(i.val:ℤ) + q (n+2)
    omega
  · have hi := i.rev.isLt
    change 0 < -(i.rev.val:ℤ) + q (n+2)
    omega

def oldSourceAt (n : Nat) (j : Row T (n+1)) (z : ActualProtected T e n) : Row T n :=
  fromSite T e n j (finProdFinEquiv (z.2.1,z.2.2.1))

def oldTargetAt (n : Nat) (k : Row T (n+1)) (z : ActualProtected T e n) : Row T n :=
  fromSite T e n k (finProdFinEquiv (z.2.1.rev,z.2.2.1.rev))

theorem reflected_projected_descent (n t : Nat) (ht : t+1 ≤ Variable.rank T n)
    (j k : Row T (n+1)) (g : Branch.Vector) (hg : present T n t g) (hp : parity g=1)
    (he : responds T ht j k g) (z : ActualProtected T e n) :
    π T ht (oldTargetAt T e n k z) = move T ht g (π T ht (oldSourceAt T e n j z)) :=
  reflected_child_action T e ht j k hg hp he z.2.1 z.2.2.1

theorem reflected_pair_protected_step (n : Nat) (x y : Tape Letter) (j k : Row T (n+1))
    (z : ActualProtected T e n)
    (h : reflectedPairAt T e (n+1) x y j k (actualProtectedMap T e n z)) :
    reflectedPairAt T e n x y (oldSourceAt T e n j z) (oldTargetAt T e n k z) z.2.2.2.2 := by
  rcases z with ⟨m,d,c,v,r⟩
  let a := angleAt T e n
  let C := (Nested.DualGauge.actual T e n).c.val
  let K := Twist.blocks n a.q
  let l := L n
  let q' := q n
  let v' := v.val+2
  let z := (m,d,c,v,r)
  let i := actualProtectedMap T e n z
  let X := a.q-residue n a m.val d.val + v'*a.q + r.val
  let Y := l*a.q-1-X
  let D := m.val*(K*C)+d.val*C+c.val
  let D' := m.rev.val*(K*C)+d.rev.val*C+c.rev.val
  let j' := oldSourceAt T e n j z
  let k' := oldTargetAt T e n k z
  have hv : v'+4 ≤ l := by have h := v.isLt; dsimp [v']; omega
  have hv2 : 2≤v' := by dsimp [v']; omega
  have hxy := actual_protected_reflected_copy n a l m.val d.val v' r.val m.isLt d.isLt hv2 hv r.isLt
  have hXin : X < l*a.q := hxy.2.2.1
  have hi : i.val = D*(l*a.q)+X := by
    change cellBase a.q l m d c + X = D*(l*a.q)+X
    dsimp [D,cellBase]
    ring
  let ix : Fin (l*a.q) := ⟨X,hXin⟩
  let w := finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (m,d),c),ix)
  let w' := finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (m.rev,d.rev),c.rev),ix.rev)
  have hw : w.val = i.val := by
    rw [hi]
    change X+(l*a.q)*(c.val+C*(d.val+K*m.val)) = D*(l*a.q)+X
    dsimp [D]
    ring
  have hW : w'.val = i.rev.val := by
    have hv := congrArg Fin.val (reflected_frame_address m d c ix)
    rw [Fin.val_rev] at hv
    change w'.val = _ at hv
    rw [hv,hw,Fin.val_rev]
    apply congrArg (fun b => b-(i.val+1))
    exact (by
      calc
        _ = q n * Twist.blocks n (q n) * (Nested.DualGauge.actual T e n).c.val * L n * q n := by
          dsimp [l,a]; ring
        _ = q (n+1) := (actual_count_factor T e n).symm)
  have hrev : i.rev.val = D'*(l*a.q)+Y := by
    rw [← hW]
    change (l*a.q-(X+1)) + (l*a.q)*(c.rev.val+C*(d.rev.val+K*m.rev.val)) =
      D'*(l*a.q)+Y
    have hYY : l*a.q-(X+1)=Y := by dsimp [Y]; omega
    rw [hYY]
    dsimp [D']
    ring
  have hx := actual_frame_occurs T e n j x (-(i.val:ℤ)) h.1.2.1 m d c
  have hy := actual_frame_occurs T e n k y (-(i.rev.val:ℤ)) h.2.2.1 m.rev d.rev c.rev
  have hx' : occurs x (-(X:ℤ)) (block n a l m.val d.val (twisted T e n j')) := by
    change occurs x (-(i.val:ℤ)+↑D*(l*a.q)) _ at hx
    have hh : -(i.val:ℤ)+↑D*(l*a.q)=-(X:ℤ) := by rw [hi]; push_cast; ring
    rwa [hh] at hx
  have hy' : occurs y (-(Y:ℤ)) (block n a l m.rev.val d.rev.val (twisted T e n k')) := by
    change occurs y (-(i.rev.val:ℤ)+↑D'*(l*a.q)) _ at hy
    have hh : -(i.rev.val:ℤ)+↑D'*(l*a.q)=-(Y:ℤ) := by rw [hrev]; push_cast; ring
    rwa [hh] at hy
  have hxx := frame_copy_triple n a l m.val d.val v' (twisted T e n j')
    (size_twisted T e n j') (by omega) (by omega) x (-(X:ℤ)) hx'
  let s' := residue n a m.rev.val d.rev.val
  let v'' := if residue n a m.val d.val=0 then l-3-v' else l-2-v'
  have hf : Y = a.q-s'+v''*a.q+(a.q-1-r.val) := by
    have ht := hxy.2.2.2
    change Y = _ at ht
    simp only [s',v'',Fin.val_rev]
    rw [show a.q-(m.val+1)=a.q-1-m.val by omega,
      show K-(d.val+1)=K-1-d.val by omega]
    exact ht
  have hyy := frame_copy_triple n a l m.rev.val d.rev.val v'' (twisted T e n k')
    (size_twisted T e n k') hxy.1 hxy.2.1 y (-(Y:ℤ)) hy'
  have A : -(X:ℤ)+↑(a.q-residue n a m.val d.val)+↑v'*a.q=-(r.val:ℤ) := by
    dsimp [X]
    ring
  have B : -(Y:ℤ)+↑(a.q-s')+↑v''*a.q=-(r.rev.val:ℤ) := by
    rw [hf,Fin.val_rev]
    push_cast
    rw [show q n-(r.val+1)=q n-1-r.val by omega]
    change -((↑(a.q-s') : ℤ) + ↑v''*a.q + ↑(a.q-1-r.val)) + ↑(a.q-s') + ↑v''*a.q = _
    ring
  rw [A] at hxx
  change Paired.triple y (-(Y:ℤ)+↑(a.q-s')+↑v''*a.q) _ _ at hyy
  rw [B] at hyy
  exact ⟨hxx,hyy⟩
theorem reflected_interval_descent (lo d t : Nat) (P : Fin (q lo) → Prop)
    (ht : t+1 ≤ Variable.rank T lo) (g : Branch.Vector) (hp : parity g=1)
    (hg : ∀ n, lo ≤ n → n < lo+d → present T n t g)
    (x y : Tape Letter) (j k : Row T (lo+d)) (i : Fin (q (lo+d)))
    (hpos : protectedInterval T e lo P d i)
    (hpair : reflectedPairAt T e (lo+d) x y j k i)
    (ha : π T (ht.trans (rank_mono T (Nat.le_add_right lo d))) k =
        move T (ht.trans (rank_mono T (Nat.le_add_right lo d))) g
          (π T (ht.trans (rank_mono T (Nat.le_add_right lo d))) j)) :
    ∃ (j₀ k₀ : Row T lo) (i₀ : Fin (q lo)),
      P i₀ ∧ reflectedPairAt T e lo x y j₀ k₀ i₀ ∧
      π T ht k₀ = move T ht g (π T ht j₀) := by
  induction d with
  | zero => exact ⟨j,k,i,hpos,hpair,ha⟩
  | succ d ih =>
    let n := lo+d
    change liftProtected T e n (protectedInterval T e lo P d) i at hpos
    obtain ⟨z,hz,hpos⟩ := hpos
    subst i
    have hpair' := reflected_pair_protected_step T e n x y j k z hpair
    let h' := ht.trans (rank_mono T (Nat.le_add_right lo d))
    have hgg := hg n (Nat.le_add_right lo d) (by omega)
    have ha' : responds T h' j k g := ha
    have hx := reflected_projected_descent T e n t h' j k g hgg hp ha' z
    exact ih (fun n hl hr => hg n hl (by omega)) (oldSourceAt T e n j z)
      (oldTargetAt T e n k z) z.2.2.2.2 hpos hpair' hx

def targetSiteAt (n : Nat) (z : ActualProtected T e n) : Sites T e n :=
  finCongr (Nested.DualGauge.actual T e n).columns (finProdFinEquiv (z.2.1.rev,z.2.2.1.rev))

theorem protected_target_site_eq (n : Nat) (k : Row T (n+1)) (z : ActualProtected T e n) :
    oldTargetAt T e n k z = older T e n k (targetSiteAt T e n z) := rfl

def terminalCentral (m : Nat) (i : Fin (q (m+1))) : Prop :=
  ∃ z : ActualProtected T e m, actualProtectedMap T e m z=i ∧
    Window.central (Scale.p (m+1)) (Nested.DualGauge.actual T e m).F.grid.J
      (Nested.DualGauge.actual T e m).k (targetSiteAt T e m z).val

private theorem matched_at_zero {n : Nat} {x y : Tape Letter} {j : Row T n}
    {i : Fin (q n)}
    (hx : Paired.triple x (-(i.val:ℤ)) (twisted T e n j) (q n))
    (hy : Paired.triple y (-(i.val:ℤ)) (twisted T e n j) (q n)) :
    x 0 = y 0 := by
  have hl : i.val < (twisted T e n j).length := by rw [size_twisted]; exact i.isLt
  have hh := (hx.2.1 i.val hl).symm.trans (hy.2.1 i.val hl)
  rw [neg_add_cancel] at hh
  exact Option.some.inj hh

theorem protected_central_predictor_agreement (m d : Nat)
    (hbirth : Variable.rank T m+1 ≤ Variable.rank T (m+1))
    (x y u : Tape Letter) (j k b : Row T ((m+1)+d)) (i : Fin (q ((m+1)+d)))
    (hpos : protectedInterval T e (m+1) (terminalCentral T e m) d i)
    (hy : reflectedPairAt T e ((m+1)+d) x y j k i)
    (hu : reflectedPairAt T e ((m+1)+d) x u j b i)
    (he : π T (hbirth.trans (rank_mono T (Nat.le_add_right (m+1) d))) k =
        π T (hbirth.trans (rank_mono T (Nat.le_add_right (m+1) d))) b) :
    y 0 = u 0 := by
  induction d with
  | zero =>
    obtain ⟨z,hz,hcentral⟩ := hpos
    subst i
    have hy' := reflected_pair_protected_step T e m x y j k z hy
    have hu' := reflected_pair_protected_step T e m x u j b z hu
    have hread := (at_split T e hbirth k b).mp he (targetSiteAt T e m z) hcentral
    rw [← protected_target_site_eq,← protected_target_site_eq] at hread
    have hu'' := hu'.2
    rw [← hread] at hu''
    exact matched_at_zero T e hy'.2 hu''
  | succ d ih =>
    let n := (m+1)+d
    change liftProtected T e n (protectedInterval T e (m+1) (terminalCentral T e m) d) i at hpos
    obtain ⟨z,hz,hpos⟩ := hpos
    subst i
    have hy' := reflected_pair_protected_step T e n x y j k z hy
    have hu' := reflected_pair_protected_step T e n x u j b z hu
    let ht := hbirth.trans (rank_mono T (Nat.le_add_right (m+1) d))
    have hread := (inherits T e ht k b).mp he (targetSiteAt T e n z)
    rw [← protected_target_site_eq,← protected_target_site_eq] at hread
    exact ih (oldSourceAt T e n j z) (oldTargetAt T e n k z) (oldTargetAt T e n b z)
      z.2.2.2.2 hpos hy' hu' hread

end
end ToralAbC.Nested.Descent.Shift.Paired.Native
