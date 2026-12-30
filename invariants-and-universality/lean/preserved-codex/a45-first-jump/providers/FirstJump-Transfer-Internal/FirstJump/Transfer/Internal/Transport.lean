import FirstJump.Transfer.Internal.Threshold
import FirstJump.Transfer.Internal.Greedy

/-! Uniform transport at the chosen comparison exponent. The predicate
on each side uses the open code at that side only. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
variable {j k m n p t : N M} {U V y : Real M} {A B : N M → Real M → Prop}
  {d w f l : Fn M} {P : N M → Prop}

theorem shiftPC' (h : Computes f l) (k : N M) : Computes f (fun i => shift (l i) k) :=
  (h.add (kon _)).succ.succ.succ

def eligible (k : N M) (U : Real M) (A : N M → Real M → Prop)
    (P : N M → Prop) (d w : Fn M) (j i : N M) :=
  P i ∧ Above U (shift j k) (A i) (d i) (w i)

def moved (k : N M) (U : Real M) (A B : N M → Real M → Prop)
    (P : N M → Prop) (d w : Fn M) (j : N M) (x : Real M) :=
  ∃ i, eligible k U A P d w j i ∧ B i x

theorem moved_mono (a : ∀ i, Region M (A i)) (b : ∀ i, Local (d i) (A i))
    (h : ∀ j, ModNull U V j) (j : N M) (x : Real M) :
    moved k U A B P d w j x → moved k V A B P d w j x :=
  fun ⟨i,⟨g,s⟩,t⟩ => ⟨i,⟨g,above_mono (a i) (b i) (h _) s⟩,t⟩

theorem moved_stream (k : N M) (h : Stream y U)
    (r : ∀ i, Region M (A i)) (o : ∀ i, Local (d i) (A i))
    (s : ∀ i, Local (l i) (B i))
    (rd : Computes (bit y) d) (rw : Computes (bit y) w) (rl : Computes (bit y) l)
    (rp : Check (bit y) P)
    (ra : Check (bit y) (fun z => A (lo z) (sample (hi z))))
    (rb : Check (bit y) (fun z => B (lo z) (sample (hi z)))) :
    ∃ V, Stream y V ∧ ∀ j x, OpenAt V j x ↔ moved k U A B P d w j x := by
  obtain ⟨e,g⟩ := h.machine
  let H := fun j i t => P i ∧ stretch (w i) (plus (d i) t) <
    stretch (size (cells y e (shift j k) (plus (d i) t) (A i)) (plus (d i) t)) (S (d i))
  apply emit rl s rb (H:=H) (P:=eligible k U A P d w)
  · let i := fun z : N M => lo (hi z)
    have u : Computes (bit y) i := ident.right.left
    have a := rd.ap u
    have n := a.add ident.right.right
    have b : Check (bit y) (fun z => A (i (lo z)) (sample (hi z))) := by
      simpa only [lo_cp,hi_cp] using ra.pre ((u.ap ident.left).pair ident.right)
    have c := cellsPC (A:=fun z => A (i z)) (shiftPC' ident.left k) n
      (fun z => (o _).upward (leP _ _)) b e
    exact (rp.pre u).both (Check.lt (shiftPC (rw.ap u) n) (shiftPC c a.succ))
  intro j i
  unfold eligible
  rw [above_iff (r i) (o i) g]
  constructor
  · rintro ⟨a,n,l,b⟩
    obtain ⟨t,rfl⟩ := apart l
    exact ⟨t,a,b⟩
  rintro ⟨t,a,b⟩
  exact ⟨a,_,leP _ _,b⟩

theorem aboveD {Γ : Type u} {C : Ctx M Γ} {b : Γ → N M} (u : Num C b)
    (U : Real M) (j : N M) (a : ChoiceDef M A) (r : Inside d) (s : Inside w) :
    D C (fun z => Above U j (A (b z)) (d (b z)) (w (b z))) := by
  apply D.exN
  let n := Num.norm (V.last C)
  let p := ((FnV.fixed r).call u).up
  let q := ((FnV.fixed s).call u).up
  have c := countD (P:=fun z => slice (fun x => stage U j (asN M z.2) x ∧ A (b z.1) x) (asN M z.2))
    (A:=C.up) (by
      apply D.exR
      let x := RV.view (V.last C.up.up)
      let i := (Num.norm (V.last C.up)).up
      exact (i.eq (cylD x n.up.up)).and
        ((stageD (RV.const _) (Num.const _) n.up.up x).and (a u.up.up.up x)))
  exact (p.le n).and ((stretchD q n).lt (stretchD c p.s))

theorem eligibleL (a : ChoiceDef M A) (r : Inside d) (s : Inside w)
    (v : LocalPred M P) (U : Real M) (j k : N M) :
    LocalPred M (eligible k U A P d w j) :=
  fun i => (v i).and (aboveD i _ _ a r s)

/-- Compactness extracts one internal bound on the contributing indices
for each clopen subset of the output. -/
theorem limit_family (a : ChoiceDef M B) (r : Inside l) (o : ∀ i, Local (l i) (B i))
    (v : LocalPred M P) {Z : Real M → Prop}
    (z : Region M Z) (b : Local m Z) (h : ∀ x, Z x → ∃ i, P i ∧ B i x) :
    ∃ n, ∀ x, Z x → ∃ i, i < n ∧ P i ∧ B i x := by
  let F := fun n x => ∃ i, i < n ∧ l i ≤ n ∧ P i ∧ B i x
  have d : ChoiceDef M F := by
    intro Γ C n x u t
    apply D.exN
    let i := Num.norm (V.last C)
    exact (i.lt u.up).and ((((FnV.fixed r).call i).le u.up).and ((v i).and (a i t.up)))
  have s (n) : Local n (F n) := by
    rintro x y e ⟨i,g,w,p,q⟩
    exact ⟨i,g,w,p,(o i).upward w _ _ e q⟩
  have f (x) (u : Z x) : ∃ n, F n x := by
    obtain ⟨i,p,t⟩ := h x u
    exact ⟨plus (S i) (l i),i,Sle.mp (leP _ _),leQ _ _,p,t⟩
  obtain ⟨n,c⟩ := compact_inside z b d s
    (fun _ _ t _ ⟨i,g,w,p,q⟩ => ⟨i,tll g t,ll w t,p,q⟩) f
  exact ⟨plus m n,fun x t => let ⟨i,g,_,p,q⟩ := c x t; ⟨i,g,p,q⟩⟩

end FirstJump.Transfer.Internal
