import IU642MarkerReduction

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}

def MSClosed (P : Real M → Prop) :=
  ∀ x, (∀ n, ∃ y, Agree x y n ∧ P y) → P x

def DefSet (P : Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M}, RV A x → D A (fun z => P (x z))
def Viable (P : Real M → Prop) (w : N M) := ∃ x, Fits x w ∧ P x

def Avoid (P : Real M → Prop) (T : N M → Real M → Prop) (n w v : N M) :=
  lo w < lo v ∧ Pre w v ∧ Viable P v ∧ ∀ x, Fits x v → ¬ T n x

theorem dviable {P : Real M → Prop} (h : DefSet P) (a : Num A i) :
    D A (fun z => Viable P (i z)) := by
  unfold Viable
  apply D.exR
  have u := RV.view (V.last A)
  exact (dfits u a.up).and (h u)

theorem dAvoid {P : Real M → Prop} {T : N M → Real M → Prop} (p : DefSet P) (t : Local T)
    (a : Num A i) (b : Num A j) (c : Num A k) :
    D A (fun z => Avoid P T (i z) (j z) (k z)) := by
  unfold Avoid
  apply D.and (b.lo.lt c.lo)
  apply D.and (D.pre b c)
  apply D.and (dviable p c)
  apply allReals
  have u := RV.view (V.last A)
  exact (dfits u c.up).imp (t a.up u).neg

def avoidNext (P : Real M → Prop) (T : N M → Real M → Prop) (n w : N M) :=
  least (Avoid P T n w)
theorem avoidStep {P : Real M → Prop} {T : N M → Real M → Prop}
    (p : DefSet P) (t : Local T) : Step (avoidNext P T) := by
  intro Γ A i j a b
  apply Num.pick (r:=fun z => First (Avoid P T (i z) (j z)))
  have m := Num.norm (V.last A)
  have n := Num.norm (V.last A.up)
  exact (dAvoid p t a.up b.up m).and
    (D.allN (r:=fun (z : Γ × M.obj) k => k < asN M z.2 → ¬ Avoid P T (i z.1) (j z.1) k)
      ((n.lt m.up).imp (dAvoid p t a.up.up b.up.up n).neg))

/-- Internal relative Baire argument on binary cylinders. All choices
are least natural codes, including the iteration along the model omega. -/
theorem cylinder_cover {P : Real M → Prop} {T : N M → Real M → Prop}
    (p : DefSet P) (t : Local T) (pc : MSClosed P) (tc : ∀ n, MSClosed (T n))
    (cover : ∀ x, P x → ∃ n, T n x) (w : N M) (nonempty : Viable P w) :
    ∃ v n, Pre w v ∧ Viable P v ∧ ∀ x, Fits x v → P x → T n x := by
  apply Classical.byContradiction
  intro no
  have step (v n) (wv : Pre w v) (pv : Viable P v) : ∃ z, Avoid P T n v z := by
    have e : ∃ x, Fits x v ∧ P x ∧ ¬ T n x := by
      apply Classical.byContradiction
      exact fun h => no ⟨v,n,wv,pv,fun x f g => Classical.byContradiction fun u => h ⟨x,f,g,u⟩⟩
    obtain ⟨x,hx,px,b⟩ := e
    have e' : ∃ k, ¬ ∃ y, Agree x y k ∧ T n y := by
      apply Classical.byContradiction
      exact fun h => b (tc n x (fun k => Classical.byContradiction fun q => h ⟨k,q⟩))
    obtain ⟨k,hk⟩ := e'
    let l := S (lo v + k)
    obtain ⟨size,fit⟩ := extend_word hx l (ltS.mpr (leP _ _))
    refine ⟨_,grow _ _,prePut _ _,⟨x,fit,px⟩,fun y fy g => hk ⟨y,?_,g⟩⟩
    exact (fit.compare fy).short (by rw [size]; exact ll (leQ _ _) (le_of_lt (next _)))
  let seq := iter w (avoidNext P T)
  have ins : Inside seq := graph_exists (Num.iter (s:=fun _ => avoidNext P T) (Num.const w)
    (Num.norm (V.root M)) (avoidStep p t (Num.norm (V.last _).up) (Num.norm (V.last _))))
  have advance (i) (d : Pre w (seq i) ∧ Viable P (seq i)) : Avoid P T i (seq i) (seq (S i)) := by
    have e : seq (S i) = avoidNext P T i (seq i) := iter_succ _ (avoidStep p t) _
    rw [e]
    exact (least_spec (P:=Avoid P T i (seq i))
      (dAvoid p t (Num.const _) (Num.const _) (Num.norm (V.root _))) (step _ _ d.1 d.2)).1
  have all (n) : Pre w (seq n) ∧ Viable P (seq n) := by
    apply D.ind (r:=fun i => Pre w (seq i) ∧ Viable P (seq i)) _ _ _ n
    · have u := (FnV.fixed ins).call (Num.norm (V.root M))
      exact (D.pre (Num.const _) u).and (dviable p u)
    · rw [show seq 0 = w from iter_zero _ (avoidStep p t)]
      exact ⟨Pre.refl _,nonempty⟩
    intro i q
    have v := advance i q
    exact ⟨q.1.trans v.2.1,v.2.2.1⟩
  have c : Chain seq := ⟨ins,fun n => (advance n (all n)).1,fun n => (advance n (all n)).2.1⟩
  let a := tape (lim seq)
  have raw : Inside (lim seq) := graph_exists
    (((FnV.fixed ins).call (Num.norm (V.root M)).s).look (Num.norm (V.root M)))
  have fits (i) : Fits a (seq i) :=
    fun j hj => (raw.bit_tape j).trans (congrArg bool (c.readout hj))
  have good : P a := by
    apply pc
    intro n
    obtain ⟨x,h,g⟩ := (all n).2
    exact ⟨x,((fits n).compare h).short (c.size n),g⟩
  obtain ⟨n,hn⟩ := cover a good
  exact (advance n (all n)).2.2.2 _ (fits (S n)) hn

theorem tail_small {x y : Real M} (h : Harm x y) (q : N M) :
    ∃ l, ∀ r, l ≤ r → band x y l r * q ≤ fac r := by
  let P := fun k => ∀ n, num x y n * q ≤ k * fac n
  obtain ⟨K,u⟩ := h
  have d : D (base M) (fun z => P (asN M z)) := by unfold P; mdef
  have a : P (K*q) := by
    intro n
    rw [mul_right_comm K]; exact mulMono (u n) _
  have b := least_spec (P:=P) d ⟨_,a⟩
  rcases casesN (least P) with e|⟨k,e⟩
  · have z := b.1
    rw [e] at z
    refine ⟨0,fun r t => ?_⟩
    have eq := bandSplit x y t
    rw [fac0,num0,zero_mul,zero_add,mul_one,mul_one] at eq
    rw [← eq]; exact ll (z r) (by rw [zero_mul]; exact zle _)
  have no := b.2 k (by rw [e]; exact next _)
  obtain ⟨l,hl⟩ : ∃ l, k * fac l < num x y l * q := by
    apply Classical.byContradiction
    exact fun nh => no (fun l => le_of_not_gt (fun u => nh ⟨l,u⟩))
  refine ⟨l,fun r lr => ?_⟩
  have z := b.1 r
  rw [e,← addOne] at z
  apply (mul_le_mul_iff_left₀ (facPos l)).mp
  apply (add_le_add_iff_left (k * fac l * fac r)).mp
  calc
    _ ≤ num x y l * q * fac r + band x y l r * q * fac l :=
      monoL _ (mulMono (le_of_lt hl) _)
    _ = (num x y r * fac l) * q := by rw [bandSplit _ _ lr]; ring
    _ = num x y r * q * fac l := by ring
    _ ≤ ((k+1)*fac r)*fac l := mulMono z _
    _ = _ := by ring
end IU823FO.CM642
