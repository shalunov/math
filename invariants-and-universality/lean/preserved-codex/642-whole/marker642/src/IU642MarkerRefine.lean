import IU642MarkerEstimate

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}

variable {F : Real M → Real M}

def Centre (m r n : N M) (a b : Real M) :=
  fac r ≤ band a b m r * S n ∧
    band a b m r * S n * precision n ≤ fac r * precision n + fac r * S n

theorem centre_symm {m r n : N M} {a b : Real M} (u : m ≤ r) (h : Centre m r n a b) :
    Centre m r n b a := by
  unfold Centre; rw [bandFlip _ _ u]; exact h

theorem centre_pair (df : MapCode F) (cf : Continuous F)
    (hf : ∀ x y, Harm x y ↔ Harm (F x) (F y))
    {n s : N M} (good : Ready F n s) :
    ∃ a b d L, width s ≤ d ∧ lo s < L ∧
      ∀ z r, L ≤ r →
        Centre (lo s) r n (F (chart n s (blank M) (splice a z d)))
          (F (chart n s (blank M) (splice b z d))) := by
  let y := row n s (blank M)
  let w := initial y (width s)
  obtain ⟨v,e,t⟩ := small_flip df cf (fun x y => (hf x y).mp) (precision n) w
  obtain ⟨k,⟨a,b,va,vb,ab,j,c⟩,upper⟩ :=
    clip_bound cf (fun x y => (hf x y).mpr) df v (S n) (precision n) (sPos n) t
  obtain ⟨l,u⟩ := uniform_map df cf j
  let d := lo v + (k+l)
  have vd : lo v ≤ d := leP _ _
  have kd : k ≤ d := ll (leP _ _) (leQ _ _)
  have ld : l ≤ d := ll (leQ _ _) (leQ _ _)
  have wv : width s ≤ lo v := by
    have h := e.1
    simpa only [w,initial,lo_tab] using h
  let L := S (lo s + j)
  have mL : lo s < L := ltS.mpr (leP _ _)
  refine ⟨a,b,d,L,ll wv vd,mL,?_⟩
  intro z r le
  have mr := le_of_lt (tll mL le)
  have a' := va.transfer (splice_start a z d) vd
  have b' := vb.transfer (splice_start b z d) vd
  have fix (p) (h : Fits p v) : chart n s (blank M) p = p := by
    apply splice_id
    have w' := (initialFits y (width s)).compare (h.restrict e)
    rwa [initial,lo_tab] at w'
  have eq := good.1 (blank M) (splice a z d) (splice b z d)
  rw [fix _ a',fix _ b'] at eq
  unfold Centre
  rw [fix _ a',fix _ b',bandInitial mr eq]
  constructor
  · have jr : j ≤ r := ll (leQ _ _) (ll (le_of_lt (next _)) le)
    apply numLater jr
    rwa [num_same (u _ _ ((splice_start _ _ _).short ld))
      (u _ _ ((splice_start _ _ _).short ld))] at c
  apply upper _ _ a' b' _ r
  intro i hi
  rw [splice_bit,splice_bit]
  split
  · exact ab _ hi
  rfl

def displayAt (F : Real M → Real M) (n s : N M) (x : Real M) :=
  F (chart n s x (blank M))

def Refines (F : Real M → Real M) (n s t : N M) :=
  lo s < lo t ∧ Ready F (S n) t ∧
    (∀ x, Agree (displayAt F n s x) (displayAt F (S n) t x) (lo s)) ∧
    ∀ x y, Price (lo s) (lo t) n x y (displayAt F (S n) t x) (displayAt F (S n) t y)

theorem refines_exists (df : MapCode F) (cf : Continuous F)
    (hf : ∀ x y, Harm x y ↔ Harm (F x) (F y))
    {n s : N M} (good : Ready F n s) : ∃ t, Refines F n s t := by
  obtain ⟨a,b,d,L,wd,ml,p⟩ := centre_pair df cf hf good
  let G := fun x => chart n s x (chooseSide n a b x)
  have dg : MapCode G := fun u =>
    dchart (Num.const n) (Num.const s) u (side_code n a b u)
  have dep (x y) (e : Agree x y (S n)) : G x = G y := by
    unfold G chooseSide
    rw [choose_input a b e,chart_dep _ _ _ (e.short (le_of_lt (next _)))]
  obtain ⟨t,z,lt',gt,h⟩ := refine_chart df cf (fun x y => (hf x y).mp) _ d L dg dep
  let tail := fun x => splice (chooseSide n a b x) z d
  have eq (x) : displayAt F (S n) t x = F (chart n s x (tail x)) := by
    unfold displayAt
    rw [h]; exact congrArg F (chart_tail _ _ _ _ _ wd)
  have mt := tll ml lt'
  refine ⟨t,mt,gt,fun x => ?_,fun x y => ?_⟩
  · rw [eq]
    exact good.1 x _ _
  rw [eq,eq]
  apply price_of_center (le_of_lt mt) (good.2 x (blank M) (tail x)) (good.2 y (blank M) (tail y))
  split
  next e => unfold tail chooseSide; rw [e]
  next e =>
    have diff : bit x n = 0 ∨ bit y n = 0 := by
      unfold bit at e ⊢
      by_cases u : M.mem n.v x.v <;> by_cases v : M.mem n.v y.v <;> simp [u,v] at e ⊢
    unfold tail chooseSide
    rcases diff with k|k
    · rw [ite_eq_left k,ite_eq_right (fun h => e (k.trans h.symm))]
      exact p z _ lt'
    rw [ite_eq_right (fun h => e (h.trans k.symm)),ite_eq_left k]
    exact centre_symm (le_of_lt mt) (p z _ lt')

theorem ddisplay {x : Γ → Real M} (df : MapCode F) (a : Num A i) (b : Num A j) (c : RV A x) :
    RV A (fun z => displayAt F (i z) (j z) (x z)) :=
  df (dchart a b c (RV.const _))

theorem drefines (df : MapCode F) (a : Num A i) (b : Num A j) (c : Num A k) :
    D A (fun z => Refines F (i z) (j z) (k z)) := by
  unfold Refines
  apply D.and (b.lo.lt c.lo)
  apply D.and (ready_def df a.s c)
  apply D.and
  · apply allReals
    have x := RV.view (V.last A)
    exact dagree (ddisplay df a.up b.up x) (ddisplay df a.s.up c.up x) b.lo.up
  apply allReals; apply allReals
  have x := (RV.view (V.last A)).up
  have y := RV.view (V.last A.up)
  exact price_def b.lo.up.up c.lo.up.up a.up.up x y
    (ddisplay df a.s.up.up c.up.up x) (ddisplay df a.s.up.up c.up.up y)
end IU823FO.CM642
