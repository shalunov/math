import YuFixedInstance

open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8114.Transport
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M} {B : Basis C}
variable {P Q : M.obj → Prop} {x y : M.obj → Real M}
variable {i j : Γ → N M} {a : Γ → M.obj}

theorem pair_total (w : N M) : cp (lo w) (hi w) = w := by
  have e (n : N M) : ∃ i j, cp i j = n := by
    apply D.ind (r:=fun n => ∃ i j, cp i j = n) _ ⟨0,0,by simp only [cp,p0,t0]⟩ _ n
    · fd
    rintro _ ⟨a,b,rfl⟩
    rcases casesN a with rfl|⟨i,rfl⟩
    · exact ⟨S b,0,by rw [cp,cp,p0,p0,ts,ps,zp]⟩
    exact ⟨i,S b,by rw [cp,cp,sp,ps i,ps]⟩
  obtain ⟨i,j,rfl⟩ := e w
  rw [lo_cp,hi_cp]

def erase (w : N M) := cp (pred (lo w)) (hi (hi w))
theorem erase_prepend (i w : N M) : erase (prepend i w) = w := by
  rw [erase,prepend,lo_cp,hi_cp,hi_cp,pred_s,pair_total]

theorem unroll (w : N M) (h : lo w ≠ 0) : prepend (lo (hi w)) (erase w) = w := by
  have e : S (pred (lo w)) = lo w := by
    rcases casesN (lo w) with a|⟨_,b⟩
    · exact (h a).elim
    rw [b,pred_s]
  rw [prepend,erase,lo_cp,hi_cp,e,pair_total,pair_total]

/-- Scan from the oldest letter. At the end the bit is the parity
of the consecutive occurrences of i at the front of the action. -/
def flipStep (i w j b : N M) : N M :=
  if look w j = i then (if b = 0 then 1 else 0) else 0
def oddFront (i w : N M) := iter 0 (flipStep i w) (lo w)
theorem scanStep (i w : N M) : Step (flipStep i w) :=
  fun j b => Num.cond (((Num.const w).look j).eq (Num.const i))
    (Num.cond (b.eq (Num.const _)) (Num.const _) (Num.const _)) (Num.const _)

theorem scanD (t w : N M) (a : Num A i) :
    Num A (fun z => iter 0 (flipStep t w) (i z)) :=
  Num.iter (s:=fun _ => flipStep t w) (Num.const _) a
    (scanStep t w (Num.norm (V.last A)).up (Num.norm (V.last A.up)))

theorem odd_push (i j w : N M) : oddFront i (prepend j w) =
    if j = i then (if oddFront i w = 0 then 1 else 0) else 0 := by
  let v := IU8111DC.child w j
  have h (m : N M) : m ≤ lo w → iter 0 (flipStep i v) m = iter 0 (flipStep i w) m := by
    apply D.ind (r:=fun m => m ≤ lo w → iter 0 (flipStep i v) m = iter 0 (flipStep i w) m) _ _ _ m
    · let n := Num.norm (V.root M)
      exact (n.le (Num.const _)).imp ((scanD _ _ n).eq (scanD _ _ n))
    · intro _
      rw [iter_zero _ (scanStep _ _),iter_zero _ (scanStep _ _)]
    intro k ih l
    rw [iter_succ _ (scanStep _ _),iter_succ _ (scanStep _ _),ih (le_of_lt (Sle.mp l))]
    unfold flipStep v
    rw [before_child w j (Sle.mp l)]
  change iter 0 (flipStep i (IU8111DC.child w j)) (lo (IU8111DC.child w j)) = _
  rw [len_child,iter_succ _ (scanStep _ _),h _ (refl _)]
  unfold flipStep
  rw [at_child]; rfl

theorem pops {i w : N M} (e : oddFront i w ≠ 0) :
    prepend i (erase w) = w ∧ oddFront i (erase w) = 0 := by
  have h : lo w ≠ 0 := fun a => e (by rw [oddFront,a,iter_zero _ (scanStep _ _)])
  have u := unroll w h
  have v : oddFront i (prepend (lo (hi w)) (erase w)) ≠ 0 := by rwa [u]
  rw [odd_push] at v
  by_cases t : lo (hi w) = i
  · rw [t] at u
    exact ⟨u,not_not.mp fun a => v (by rw [ite_eq_left t,ite_eq_right a])⟩
  exact (v (ite_eq_right t)).elim

def toggle (i w : N M) := if oddFront i w = 0 then prepend i w else erase w
theorem twice (i w : N M) : toggle i (toggle i w) = w := by
  by_cases e : oddFront i w = 0
  · have v : oddFront i (prepend i w) ≠ 0 := by
      rw [odd_push,ite_eq_left rfl,ite_eq_left e]; exact nz
    unfold toggle; rw [ite_eq_left e,ite_eq_right v,erase_prepend]
  unfold toggle; rw [ite_eq_right e,ite_eq_left (pops e).2,(pops e).1]

open Computes
theorem toggle_pc (o : Fn M) (i : N M) : Computes o (toggle i) := by
  have h : Computes o (oddFront i) :=
    loop (s:=flipStep i) ident.left (kon 0)
      ((Check.eq (ident.left.look ident.right.left) (kon i)).choose
        (ident.right.right.ifz (kon 1) (kon 0)) (kon 0))
  exact h.ifz (ident.left.succ.pair ((kon i).pair ident.right))
    (ident.left.prev.pair ident.right.right)

theorem permutes {F : N M → Real M → Real M} (d : Fields F) (v : ∀ i x, F i (F i x) = x)
    (i w : N M) (x : Real M) : atWord F (toggle i w) x = atWord F w (F i x) := by
  by_cases e : oddFront i w = 0
  · rw [toggle,ite_eq_left e,reads_prepend d]
  have a := reads_prepend d i (erase w) (F i x)
  rw [(pops e).1,v] at a
  rw [toggle,ite_eq_right e,a]

theorem row_permutation {F : N M → Real M → Real M} {T : Real M → Real M}
    (d : Fields F) (v : ∀ i x, F i (F i x) = x) (m : RealMap T) (i : N M) :
    (∀ o, Computes o (toggle i)) ∧ (∀ w, toggle i (toggle i w) = w) ∧
    ∀ x w j, bit (array F T (F i x)) (cp w j) = bit (array F T x) (cp (toggle i w) j) := by
  refine ⟨fun o => toggle_pc o i,twice i,fun x w j => ?_⟩
  rw [array_bit d m,array_bit d m,lo_cp,hi_cp,lo_cp,hi_cp,permutes d v]

end IU8114.Transport
