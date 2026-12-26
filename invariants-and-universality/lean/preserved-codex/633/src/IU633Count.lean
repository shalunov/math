import IU633Images
open IU16410 IU823FO IU823FO.Machine Classical
noncomputable section
namespace IU633FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

theorem atLast {f : M.obj → M.obj} (h : V (base M) f) (A : Ctx M Γ) :
    V A.up (fun x => f x.2) := by
  apply h.pull (r:=Prod.snd)
  intro g hg
  rcases hg with rfl|⟨c,rfl⟩
  · exact .inl rfl
  · exact Ctx.param _ _

theorem count_image {X : M.obj} {f : M.obj → M.obj} (d : V (base M) f)
    (h : (model M).count M.omega X) :
    (model M).count M.omega (img M X f) := by
  obtain ⟨g,eg⟩ := h
  let P (y : M.obj) (i : N M) := ∃ x, M.mem x X ∧ y = f x ∧ M.mem (M.ordered x i.v) g
  have pd {Γ : Type u} {A : Ctx M Γ} {y : Γ → M.obj} {i : Γ → N M}
      (a : V A y) (b : Num A i) : D A (fun t => P (y t) (i t)) := by
    unfold P
    apply D.ex
    exact ((V.last _).mem (V.const _)).and
      ((a.up.eq (atLast d _)).and (((V.last _).ord b.up.v).mem (V.const _)))
  let pos (y) := pick 0 (Smallest (P y))
  have defn : V (base M) (fun y => (pos y).v) := by
    apply Num.v
    unfold pos
    apply Num.pick
    unfold Smallest
    repeat' first | with_reducible apply pd | fo1
  have ok (y) (hy : M.mem y (img M X f)) : P y (pos y) := by
    obtain ⟨x,hx,rfl⟩ := (img_mem _ d _).mp hy
    obtain ⟨t,ht,e⟩ := eg.1.2.2 _ hx
    obtain ⟨i,hi⟩ := least (P:=P (f x)) (pd (V.const _) (Num.norm (V.root _)))
      ⟨⟨t,ht⟩,x,hx,rfl,e⟩
    unfold pos
    rw [pick_spec hi (fun _ u => u.eq hi)]
    exact hi.1
  obtain ⟨k,hk,_⟩ := formEmb (X:=img M X f) (Y:=M.omega) defn (fun _ _ => N.ok _) (by
    intro y z hy hz eq
    obtain ⟨a,_,ha,la⟩ := ok y hy
    obtain ⟨b,_,hb,lb⟩ := ok z hz
    rw [eq] at la
    exact ha.trans ((congrArg f (eg.2 a b _ la lb)).trans hb.symm))
  exact ⟨k,hk⟩

/-- A single class is internally countable via its least agreeing tail and finite head. -/
def beyond (r s : Real M) (n : N M) := ∀ i, n ≤ i → bit r i = bit s i
def boundAt (r s : Real M) := pick 0 (Smallest (beyond r s))
def headAt (r s : Real M) := tab (boundAt r s) (bit s)

theorem byTail (r s : Real M) (e : E0 r s) : beyond r s (boundAt r s) := by
  obtain ⟨n,h⟩ := least (P:=beyond r s) (by
    unfold beyond
    apply D.allN; apply D.imp; · fo
    exact Num.eq ((RV.const _).bit.call (Num.norm (V.last _)))
      ((RV.const _).bit.call (Num.norm (V.last _)))) e
  unfold boundAt; rw [pick_spec h (fun _ u => u.eq h)]; exact h.1

theorem headDef {x : Γ → Real M} (r : Real M) (d : RV A x) :
    Num A (fun a => headAt r (x a)) := by
  apply Num.tab _ d.bit
  unfold boundAt
  apply Num.pick
  have bd {Δ : Type u} {B : Ctx M Δ} {y : Δ → Real M} {i : Δ → N M}
      (v : RV B y) (u : Num B i) : D B (fun t => beyond r (y t) (i t)) := by
    unfold beyond
    apply D.allN; apply D.imp
    · exact u.up.le (Num.norm (V.last _))
    exact Num.eq ((RV.const _).bit.call (Num.norm (V.last _)))
      (v.up.bit.call (Num.norm (V.last _)))
  unfold Smallest
  exact (bd d.up (Num.norm (V.last _))).and
    (D.allN (r:=fun (a : Γ × M.obj) i => i < asN M a.2 → ¬ beyond r (x a.1) i)
      ((Num.lt (Num.norm (V.last _)) (Num.norm (V.last _).up)).imp
        (bd d.up.up (Num.norm (V.last _))).neg))

theorem head_inj {r s t : Real M} (u : E0 r s) (v : E0 r t)
    (e : headAt r s = headAt r t) : s = t := by
  have l := congrArg lo e
  simp only [headAt,lo_tab] at l
  apply Real.by_bit
  intro i
  rcases total (boundAt r s) i with a|a
  · exact (byTail r s u i a).symm.trans (byTail r t v i (l ▸ a))
  · exact (look_tab (bitIn s) a).symm.trans
      ((congrArg (fun w => look w i) e).trans (look_tab (bitIn t) (l ▸ a)))

def unpack (M : Model.{u}) (s : M.obj) := tape (val M s)
theorem unpack_code (r : Real M) : unpack M (code r) = r := by
  unfold unpack code
  rw [(bitIn r).graph.fun_eq]
  exact Real.by_bit fun i => ((bitIn r).bit_tape _).trans (bit_bool _ _)

theorem count_class (r : Real M) : (model M).count M.omega (cls r) := by
  have d : V (base M) (fun x => (headAt r (unpack M x)).v) :=
    (headDef r (FnV.tape (FnV.rd (V.root M)))).v
  obtain ⟨g,h,_⟩ := formEmb (X:=cls r) (Y:=M.omega) d (fun _ _ => N.ok _) (by
    intro x y hx hy e
    obtain ⟨s,rfl,u⟩ := (class_spec _ _).mp hx
    obtain ⟨t,rfl,v⟩ := (class_spec _ _).mp hy
    rw [unpack_code,unpack_code] at e
    exact congrArg code (head_inj u v (N.ext e)))
  exact ⟨g,h⟩

end IU633FO
