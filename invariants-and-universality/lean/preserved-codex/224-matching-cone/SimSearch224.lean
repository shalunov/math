import SimPrim224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
open IU823FO.Machine
variable {x y W r₀ : Real M} {o g h p q : Fn M} {j : M.obj} {m n w i : N M}
variable {a₀ b₀ c₀ : N M}

def scanStep (g : Fn M) (w i j z : N M) :=
  let a := g (cp w (cp i j))
  if z = 0 then if a = 0 then 1 else if pred a = 0 then S (S j) else 0 else z

def scan (g : Fn M) (w i n : N M) := iter 0 (scanStep g w i) n
def seek (g : Fn M) (k : N M) := pred (scan g (lo k) (hi k) (lo (lo k)))

theorem seekC (a : Computes o g) : Computes o (seek g) := by
  let v := Computes.ident (o:=o)
  let u := a.ap (v.left.left.pair (v.left.right.pair v.right.left))
  exact (Computes.loop (s:=fun k => scanStep g (lo k) (hi k)) v.left.left (Computes.kon 0)
    (v.right.right.ifz (u.ifz (Computes.kon 1)
      (u.prev.ifz v.right.left.succ.succ (Computes.kon 0))) v.right.right)).prev

theorem scan_step (a : Inside g) (w i : N M) : Step (scanStep g w i) := by
  obtain ⟨_,rfl⟩ := a.repr
  intro Γ A j k u v
  unfold scanStep; fw

theorem scanS (a : Inside g) (w i n : N M) :
    scan g w i (S n) = scanStep g w i n (scan g w i n) := iter_succ _ (scan_step a w i) _

theorem scan_hold (a : Inside g) (l : n ≤ m) (h : scan g w i n ≠ 0) :
    scan g w i m = scan g w i n := by
  apply D.ind (r:=fun k => n ≤ k → scan g w i k = scan g w i n) _ _ _ m l
  · obtain ⟨_,rfl⟩ := a.repr; unfold scan scanStep; fw
  · intro t; rw [anti t (zle _)]
  intro k v t
  rcases t with e|e
  · rw [e]
  rw [scanS a,v (ltS.mp e),scanStep]
  exact ite_eq_right h

theorem searching (a : Inside g) (s : Sim r₀ g p)
    (lt : ∀ j, j < m → p (cp i j) ≠ 0) (n) (l : n ≤ m) :
    (∀ k, scan g (Cyl r₀ k) i n = 0 ∨ scan g (Cyl r₀ k) i n = 1) ∧
    Stable r₀ (fun w => scan g w i n = 0) := by
  let R := fun n => n ≤ m → (∀ k, scan g (Cyl r₀ k) i n = 0 ∨ scan g (Cyl r₀ k) i n = 1) ∧
    Stable r₀ (fun w => scan g w i n = 0)
  have d : D (base M) (fun x => R (asN M x)) := by
    obtain ⟨_,rfl⟩ := a.repr
    unfold R Stable scan scanStep; track224
  apply D.ind (r:=R) d _ _ n l
  · exact fun _ => ⟨fun k => .inl (iter_zero _ (scan_step a _ _)),
      0,fun w _ _ => iter_zero _ (scan_step a _ _)⟩
  intro j ih le
  obtain ⟨u,v⟩ := ih (.inr (Sle.mp le))
  have b := lt j (Sle.mp le)
  constructor
  · intro k
    rw [scanS a,scanStep]
    rcases u k with h|h
    · simp only [h,ite_true]
      rcases (s (cp i j)).1 k with e|e
      · exact .inr (ite_eq_left e)
      exact .inl (by rw [e,ite_eq_right (sn _),pred_s,ite_eq_right b])
    exact .inr (by simp only [h,ite_eq_right nz])
  apply (v.and (s (cp i j)).st).imp
  intro w h
  simp only [scanS a,scanStep,h.1,h.2,ite_true,ite_eq_right (sn _),pred_s,ite_eq_right b]

theorem seek_sim (a : Inside g) (s : Sim r₀ g p) (t : Fn M)
    (u : ∀ i, p (cp i (t i)) = 0 ∧ ∀ j, j < t i → p (cp i j) ≠ 0) :
    Sim r₀ (seek g) t := by
  intro i
  obtain ⟨hit,lt⟩ := u i
  obtain ⟨v,e⟩ := searching a s lt _ (refl _)
  constructor
  · intro n
    simp only [seek,lo_cp,hi_cp,Cyl,lo_tab]
    rcases total n (t i) with l|l
    · rcases (searching a s lt n l).1 n with d|d <;>
        exact .inl (by unfold Cyl at d; rw [d]; first | exact pred0 | exact pred_s _)
    change pred (scan g (Cyl r₀ n) i n) = 0 ∨ pred (scan g (Cyl r₀ n) i n) = S (t i)
    have h : scan g (Cyl r₀ n) i (S (t i)) = 1 ∨
        scan g (Cyl r₀ n) i (S (t i)) = S (S (t i)) := by
      rw [scanS a,scanStep]
      rcases v n with h|h
      · simp only [h,ite_true]
        rcases (s (cp i (t i))).1 n with d|d
        · exact .inl (ite_eq_left d)
        exact .inr (by rw [d,ite_eq_right (sn _),pred_s,ite_eq_left hit])
      exact .inl (by simp only [h,ite_eq_right nz])
    rcases h with h|h
    · exact .inl (by rw [scan_hold (w:=Cyl r₀ n) (i:=i) a (Sle.mpr l)
        (by rw [h]; exact nz),h]; exact pred_s _)
    exact .inr (by rw [scan_hold (w:=Cyl r₀ n) (i:=i) a (Sle.mpr l)
      (by rw [h]; exact sn _),h,pred_s])
  have cap : Stable r₀ (fun w => S (t i) ≤ lo w) := ⟨_,fun _ h _ => h⟩
  apply (cap.and (e.and (s (cp i (t i))).st)).imp
  intro w b
  have h : scan g w i (S (t i)) = S (S (t i)) := by
    simp only [scanS a,scanStep,b.2.1,b.2.2,hit,ite_true,ite_eq_right (sn _),pred_s]
  rw [seek,lo_cp,hi_cp,scan_hold a b.1 (by rw [h]; exact sn _),h,pred_s]

end Joined224
