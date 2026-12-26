import IU221Classes
open IU16410 IU823FO IU821FO IU222FO
noncomputable section
namespace IU221FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}
variable {I e a Y F H : M.obj}

open IU823FO.Machine (Smallest least)

def NextDef (M : Model.{u}) (T : N M → N M → N M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M},
    Num A i → Num A j → Num A k → D A (fun t => T (i t) (j t) (k t))

/-- Least successors and internal recursion, with an arbitrary invariant. -/
theorem branch {P : N M → Prop} {T : N M → N M → N M → Prop}
    (p : LocalPred M P) (d : NextDef M T) {b : N M} (hb : P b)
    (go : ∀ n w, P w → ∃ t, T n w t) (step : ∀ n w t, T n w t → P t) :
    ∃ c : Fn M, Inside c ∧ c 0 = b ∧ ∀ n, T n (c n) (c (S n)) := by
  let g (n w : N M) := pick 0 (Smallest (T n w))
  have gD : Step g := by
    intro Γ A i j u v
    apply Num.pick (r:=fun t => Smallest (T (i t) (j t)))
    let a := Num.norm (V.last A)
    let b := Num.norm (V.last A.up)
    exact (d u.up v.up a).and (D.allN ((b.lt a.up).imp (d u.up.up v.up.up b).neg))
  have gT (n w) (h : P w) : T n w (g n w) := by
    obtain ⟨m,t⟩ := least (P:=T n w) (d (Num.const n) (Num.const w)
      (Num.norm (V.root _))) (go n w h)
    rw [show g n w = m from pick_spec t (fun _ u => u.eq t)]
    exact t.1
  let c := iter b g
  have h : Inside c := graph_exists (Num.iter (s:=fun _ => g) (Num.const b)
    (Num.norm (V.root _)) (gD (Num.norm (V.last _)).up (Num.norm (V.last _))))
  have ok (n) : P (c n) := by
    apply D.ind (r:=fun i => P (c i)) (p ((FnV.fixed h).call (Num.norm (V.root _)))) _ _ n
    · rwa [show c 0 = b from iter_zero b gD]
    intro i ih
    rw [show c (S i) = g i (c i) from iter_succ b gD i]
    exact step _ _ _ (gT _ _ ih)
  refine ⟨c,h,iter_zero b gD,fun n => ?_⟩
  rw [show c (S n) = g n (c n) from iter_succ b gD n]
  exact gT n _ (ok n)

def Ext (w v : N M) :=
  lo w < lo v ∧ ∀ a : Real M, InCyl a v → InCyl a w

theorem extD (u : Num A i) (v : Num A j) :
    D A (fun t => Ext (i t) (j t)) := by unfold Ext; jl

theorem ext_cyl {a : Real M} {w n : N M} (hw : InCyl a w) (lt : lo w < n) :
    Ext w (Cyl a n) :=
  ⟨by rwa [Cyl,lo_tab],fun _ hy => hw.transfer ((agreeCyl hy).mono (.inr lt))⟩

theorem fusion {c : Fn M} (h : Inside c) (step : ∀ i, Ext (c i) (c (S i))) :
    ∃ x : Real M, ∀ i, InCyl x (c i) := by
  obtain ⟨u,rfl⟩ := h.repr
  let w := val M u
  have len (i) : i ≤ lo (w i) := by
    apply D.ind (r:=fun j => j ≤ lo (w j)) _ (zle _) _ i
    · unfold w; jl
    exact fun j ih => Sle.mpr (llt ih (step j).1)
  have along (i j) (le : i ≤ j) (a : Real M) (e : InCyl a (w j)) : InCyl a (w i) := by
    revert le e
    apply D.ind (r:=fun k => i ≤ k → InCyl a (w k) → InCyl a (w i)) _ _ _ j
    · unfold w; jl
    · intro g; rw [anti g (zle _ )]; exact id
    intro k ih g r
    rcases g with eq|lt
    · rw [eq]; exact r
    exact ih (ltS.mp lt) ((step k).2 a r)
  let L (i) := look (w (S i)) i
  have t : Inside L := graph_exists (by unfold L w; jl)
  refine ⟨tape L,fun i j l => ?_⟩
  let m := plus i (S j)
  obtain ⟨a,s⟩ := realize (w m)
  have g := along i m (leP _ _) a s
  have q := along (S j) m (leQ _ _) a s
  exact (t.bit_tape j).trans ((q j (tll (next j) (len _))).symm.trans (g j l))

theorem dense_point {U : Real M} (h : Dense U) :
    ∃ x : Real M, AllOpen U x := by
  let T (n w v : N M) := Ext w v ∧ ∀ a, InCyl a v → OpenAt U n a
  have d : NextDef M T := by
    intro Γ A i j k a b c
    apply D.and (extD b c)
    jl
  have t (n w) : ∃ v, T n w v := by
    obtain ⟨a,p,r⟩ := h n w
    obtain ⟨k,hk⟩ := openO _ _ a r
    let l := S (plus (lo w) k)
    refine ⟨Cyl a l,ext_cyl p (llt (leP _ _) (next _)),fun b g => ?_⟩
    exact hk b ((agreeCyl g).mono (ll (leQ _ _) (.inr (next _))))
  obtain ⟨c,hc,_,r⟩ := branch (P:=fun _ : N M => (0:N M) = 0) (fun _ => by fo)
    d (b:=0) rfl (fun n w _ => t n w) (fun _ _ _ _ => rfl)
  obtain ⟨x,hx⟩ := fusion hc (fun n => (r n).1)
  exact ⟨x,fun n => (r n).2 x (hx _)⟩

end IU221FO
