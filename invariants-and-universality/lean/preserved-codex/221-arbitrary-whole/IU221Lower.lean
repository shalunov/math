import IU221Comparison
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


variable {W C : Real M} {n m p q b : N M}

def Freeze (p q : N M) := Ext p q ∧
  ∀ i, lo p ≤ i → i < lo q → lo i < lo p → IU823FO.bool (look q i) = 0

def Trial (W C : Real M) (n m : N M) (z x : Real M) :=
  test W C n m x (addBits x z)

theorem freezeD (u : Num A i) (v : Num A j) : D A (fun t => Freeze (i t) (j t)) := by
  apply D.and (extD u v)
  jl

theorem trialD (W C : Real M) (u : Num A i) (v : Num A j) (z : RV A x) (w : RV A y) :
    D A (fun t => Trial W C (i t) (j t) (x t) (y t)) :=
  testD W C u v w (addD w z)

theorem trialR (W C : Real M) (n m : N M) (z : Real M) : Region M (Trial W C n m z) :=
  fun a => trialD _ _ (Num.const _) (Num.const _) (RV.const _) a

theorem trialL (W C : Real M) (n m : N M) (z : Real M) :
    Local m (Trial W C n m z) :=
  fun _ _ t => test_move t (add_move t (fun _ _ => rfl))

/-- Parameter-dependent internal count of a level, including nonstandard levels. -/
theorem size_param {P : Γ → Real M → Prop} (n : Num A i)
    (d : D A.up.up (fun t => P t.1.1 (view M t.2))) :
    Num A (fun t => size (P t) (i t)) := by
  apply countD (P:=fun t => slice (P t) (i t))
  apply D.exR
  exact ((Num.norm (V.last A)).up.eq
    (cylD (RV.view (V.last A.up)) n.up.up)).and d

def Low (W C : Real M) (b i p q : N M) :=
  Freeze p q ∧
    stretch (size (Trial W C i (lo q) (unword q)) (lo q)) (plus b (S i)) ≤ pow (lo q)

theorem lowD (W C : Real M) (b : N M) : NextDef M (Low W C b) := by
  intro Γ A i j k t p q
  let h := size_param (P:=fun a => Trial W C (i a) (lo (k a)) (unword (k a))) q.lo
    (trialD _ _ t.up.up q.lo.up.up (unwordD q.up.up) (RV.view (V.last _)))
  exact (freezeD p q).and ((stretchD h ((Num.const _).add t.s)).le
    (stretchD (Num.const _) q.lo))

theorem frozen_tail {c : Fn M} (h : Inside c) (g : ∀ n, Freeze (c n) (c (S n)))
    {z : Real M} (hz : ∀ n, InCyl z (c n)) (x : Real M) : RowTail (addBits x z) x := by
  have d : Inside (fun i => lo (c i)) :=
    graph_exists ((FnV.fixed h).call (Num.norm (V.root _))).lo
  have l := fun i => (g i).1.1
  intro i
  refine ⟨lo (c (S i)),fun j hj => ?_⟩
  obtain ⟨m,lt,a,b⟩ := interval d l (ll hj (cpR i j))
  apply zero_bit
  rw [hz (S m) _ b]
  exact (g m).2 _ a b (by rw [lo_cp]; exact tll (Sle.mp lt) (rising d l m))

theorem cheap_chain (ad : AD M) {c : Fn M} (h : Inside c)
    (g : ∀ n, Low W C b n (c n) (c (S n))) {z : Real M} (hz : ∀ n, InCyl z (c n)) :
    Thin (fun x => ∃ i, ∀ m, Trial W C i m z x) b := by
  let D (i : N M) (x : Real M) := Trial W C i (lo (c (S i))) (unword (c (S i))) x
  have u : ChoiceDef M D := by
    intro Γ A i x a t
    let q := (FnV.fixed h).call a.s
    exact trialD _ _ a q.lo (unwordD q) t
  have l (i) : Thin (D i) (plus b (S i)) :=
    thin_of_size (trialR _ _ _ _ _) (trialL _ _ _ _ _) (g i).2
  apply (thin_sum ad u l).sub
  rintro x ⟨i,v⟩
  have e := (hz (S i)).same (unword_cyl _)
  exact ⟨i,test_move (fun _ _ => rfl) (add_move (fun _ _ => rfl) e) (v _)⟩

theorem uniform_lower (ad : AD M) (d : Presents I e a F W C) (h : Large W b) :
    ∃ n p k : N M, ∀ q, Freeze p q →
      pow (lo q) < stretch (size (Trial W C n (lo q) (unword q)) (lo q)) k := by
  obtain ⟨m,E,he,hu⟩ := truncate_open W (S b)
  apply Classical.byContradiction
  intro bad
  have go (i p) : ∃ q, Low W C (S b) i p q := by
    apply Classical.byContradiction
    intro ne
    exact bad ⟨i,p,plus (S b) (S i),fun q t => (total _ _).resolve_left
      (fun r => ne ⟨q,t,r⟩)⟩
  let O := unword (0 : N M)
  let zero := addBits O O
  obtain ⟨c,hc,c0,g⟩ := branch (P:=fun _ : N M => (0:N M) = 0) (fun _ => by fo)
    (lowD W C (S b)) (b:=Cyl zero m) rfl (fun i p _ => go i p) (fun _ _ _ _ => rfl)
  obtain ⟨z,hz⟩ := fusion hc (fun i => (g i).1.1)
  have first : Agree zero z m := agreeCyl (c0 ▸ hz 0)
  have same (x : Real M) : Agree (addBits x z) x m := by
    intro i hi
    apply zero_bit
    rw [← first i hi]
    simp only [zero,add_bit,ite_true]
  have cheap := cheap_chain ad hc g hz
  have extra := translate_thin (P:=OpenAt E (S b)) (n:=S b) ⟨E,he,fun _ => id⟩ z
  apply (large_iff _ _).mp h
  apply (cheap.either extra).sub
  intro x hx
  by_cases q : OpenAt W 0 (addBits x z)
  · exact .inr ((hu _ q).resolve_left (fun r => hx (stage_open _ (stageL _ _ _ _ _ (same x) r))))
  exact .inl (same_tests d hx q (unchanged I e a F
    (frozen_tail hc (fun i => (g i).1) hz x)).symm)

end IU221FO
