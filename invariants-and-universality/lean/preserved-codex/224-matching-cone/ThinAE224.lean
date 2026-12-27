import FirstWords224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

open IU222FO.Dyadic
variable {B : Real M} {k m L : N M}

theorem paid (B : Real M) (k m L : N M) (t : ∀ i, i < m → lens B k i ≤ L) :
    stretch (IU863.cost (lens B k) k m L) 1 ≤
      plus (stretch (size (used B (S k) m) L) (S k)) (IU863.cost (IU863.lengths (S k)) (S k) m L) := by
  have u := lensIn B k
  have g := IU863.lengths_inside (M:=M) (S k)
  apply D.ind (r:=fun j => (∀ i, i < j → lens B k i ≤ L) →
    stretch (IU863.cost (lens B k) k j L) 1 ≤
      plus (stretch (size (used B (S k) j) L) (S k))
        (IU863.cost (IU863.lengths (S k)) (S k) j L)) _ _ _ m t
  · let j := Num.norm (V.root M)
    apply D.imp
    · apply D.allN
      let r := Num.norm (V.last (base M))
      exact (r.lt j.up).imp (((FnV.fixed u).call r).le (Num.const _))
    exact (stretchD (costD u k L j) (Num.const _)).le
      ((stretchD (sized (usedD _ _) j (Num.const _)) (Num.const _)).add (costD g _ _ j))
  · intro _; rw [IU863.cost_zero u,zero_stretch]; exact zle _
  intro i ih a
  have z := ih (fun j v => a j (trans v (next _)))
  rw [IU863.cost_step u,stretch_add,IU863.cost_step g]
  have dbl (n : N M) : stretch (IU863.pow2 (plus k n)) 1 = IU863.pow2 (plus (S k) n) := by
    change stretch _ (S 0) = _
    rw [stretch_s,stretch_zero,sp,IU863.pow_step]
  rw [dbl]
  by_cases p : chosen B (S k) i
  · have w := a i (next i)
    rw [lens,ite_eq_left p] at w
    rw [usedSucc p a,stretch_add,pieceCount _ w,show lens B k i = lo i from ite_eq_left p,add_swap]
    exact sum_mono z (leP _ _)
  have r : used B (S k) (S i) = used B (S k) i := by
    funext x; apply propext
    constructor
    · rintro ⟨j,l,y,v⟩
      rcases ltS.mp l with rfl|q
      · exact (p y).elim
      exact ⟨j,q,y,v⟩
    exact fun ⟨j,l,y,v⟩ => ⟨j,trans l (next _),y,v⟩
  rw [r,show lens B k i = IU863.lengths (S k) i from ite_eq_right p,← add_assoc]
  exact monoL _ z

theorem thinCost (h : Bound B (S k)) (t : ∀ i, i < m → lens B k i ≤ L) :
    IU863.cost (lens B k) k m L ≤ IU863.pow2 L := by
  obtain ⟨a,q⟩ := finite_bound (IU863.lengths_inside (S k)) m
  have r (i) (v : i < m) := ll (t i v) (leP L a)
  have z := ll (paid B k m _ r) (sum_mono (usedBound h r)
    (IU863.geometric _ _ _ (fun i v => ll (q i v) (leQ L a))))
  have e := cancel_stretch (n:=(1:N M)) (m:=IU863.cost (lens B k) k m (plus L a))
    (k:=pow (plus L a)) (by
      change _ ≤ stretch _ (S 0)
      rw [stretch_s,stretch_zero]; exact z)
  rw [scaleCost (lensIn _ _) _ _ t,pow,stretch_assoc] at e
  exact cancel_stretch e

theorem ofThin {P : Real M → Prop} (h : Vanishes (fun x => ¬P x)) : IU863.AE P := by
  intro k
  obtain ⟨B,p,c⟩ := h (S k)
  let b := fun n : N M => bit (unword (lo n)) (hi n)
  have v : Inside b := graph_exists
    (bitD (unwordD (Num.norm (V.root M)).lo) (Num.norm (V.root M)).hi)
  refine ⟨lens B k,b,lensIn _ _,v,fun _ _ => thinCost p,?_⟩
  intro x hx
  obtain ⟨i,u,g⟩ := pickWord (c x hx)
  refine ⟨i,fun j hj => ?_⟩
  rw [lens,ite_eq_left u] at hj
  unfold b; rw [lo_cp,hi_cp,g _ hj]
  exact (bit_bool _ _).symm

theorem thin_ae (P : Real M → Prop) :
    Vanishes (fun x => ¬P x) ↔ IU863.AE P := ⟨ofThin,toThin⟩

end Joined224
