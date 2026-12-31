import CohenInternal.Capital
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenInternal
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}
variable {X Y Z : Γ → Real M} {I J K₀ H L Q T : Γ → N M} {p : N M}

def crossed (e d : N M) (V G : Real M) (l j n h : N M) (z : Real M) :=
  ∃ w, w < h ∧ trial e V (sample w) (lo w) h z ∧
    n ≤ lo (account e d V (sample w) G l j (S (lo w)))

theorem crossed_stages (e d : N M) (V G : Real M) (l j : N M) :
    Stages (jump (jump V)) (crossed e d V G l j) := by
  constructor
  · rintro n h x y g ⟨w,a,b,r⟩
    exact ⟨w,a,trialL _ _ _ _ _ _ _ g b,r⟩
  · rintro n h t g x ⟨w,a,b,r⟩
    exact ⟨w,tll a g,writes.grow b g,r⟩
  unfold crossed
  apply checkSome _ ident.right.left
  have v := (le_jump V).trans (le_jump _)
  have f : Computes (bit (jump (jump V)))
      (fun i => account e d V (sample (hi i)) G l j (S (lo (hi i)))) :=
    ((accountPC e d V G l j).ap (ident.right.pair ident.right.left.succ)).cong
      fun _ => by simp only [lo_cp,hi_cp]
  exact (writesPC e ((Digits.fixed v).weave (Digits.word ident.left.right.right))
    ident.left.right.left ident.right.left (Digits.word ident.right)).both
    (Check.le ident.left.left f.left)

theorem crossedR (e d : N M) (V G : Real M) (l j n h : N M) :
    Region M (crossed e d V G l j n h) := by
  have a := crossed_stages e d V G l j
  intro Γ C z r
  exact checked_region (a.localAt _ _) (a.check (kon n) (kon h) ident) r

theorem crossed_of_hit (v : Runs e (join V s) B)
    (hit : n ≤ lo (account e d V B G l j (S k))) :
    ∃ h, crossed e d V G l j n h s := by
  obtain ⟨t,g⟩ := Runs.prefix v k
  have a := sample_agrees B k
  refine ⟨plus t (S (Cyl B k)),Cyl B k,tll (next _) (leQ _ _),?_⟩
  rw [show lo (Cyl B k) = k from lo_tab _ _,← account_agree e d V G l j a]
  exact ⟨(g.change a).grow (leP _ _),hit⟩

def clear (e d : N M) (V B G : Real M) (l j n k : N M) :=
  ∀ i, i ≤ k → lo (account e d V B G l j i) < n

theorem clearD (e d : N M) (V G : Real M) (l j n : N M) (b : RV C X) (k : Num C K₀) :
    D C (fun i => clear e d V (X i) G l j n (K₀ i)) := by
  apply D.allN
  let i := Num.norm (IU823FO.V.last C)
  exact (i.le k.up).imp ((accountD _ _ _ _ _ _ b.up i).lo.lt (Num.const _))

theorem clear.step (a : clear e d V B G l j n k)
    (b : lo (account e d V B G l j (S k)) < n) (c : Agree B y k) :
    clear e d V y G l j n (S k) := by
  intro i le
  rcases casesN i with rfl|⟨q,rfl⟩
  · rw [account_zero,← account_zero e d V B G l j]
    exact a _ (zle _)
  have lq := ltS.mp (Sle.mp le)
  rw [← account_agree e d V G l j (c.mono lq)]
  rcases lq with rfl|lq
  · exact b
  exact a _ (Sle.mpr lq)

def portion (e d : N M) (V B G : Real M) (l j n h k : N M) (z : Real M) :=
  crossed e d V G l j n h z ∧ trial e V B k h z

theorem portionR (e d : N M) (V B G : Real M) (l j n h k : N M) :
    Region M (portion e d V B G l j n h k) :=
  fun z => (crossedR _ _ _ _ _ _ _ _ z).and (trialR _ _ _ _ _ z)

theorem portionL (e d : N M) (V B G : Real M) (l j n h k : N M) :
    Local h (portion e d V B G l j n h k) :=
  fun _ _ a r => ⟨(crossed_stages _ _ _ _ _ _).localAt _ _ _ _ a r.1,
    trialL _ _ _ _ _ _ _ a r.2⟩

theorem later_hit (a : clear e d V B G l j n k) (g : trial e V B k h s)
    (wrote : trial e V y m h s) (hit : n ≤ lo (account e d V y G l j (S m))) :
    k ≤ m := by
  apply (total _ _).resolve_right
  intro bad
  have r : Agree B y m := fun i l => out_definite (g i (tll l (le_of_lt bad))) (wrote i l)
  rw [← account_agree e d V G l j r] at hit
  exact nlt hit (a _ (Sle.mpr bad))

theorem portion_zero (a : clear e d V B G l j n h) :
    size (portion e d V B G l j n h h) h = 0 := by
  apply Card.value
  refine Card.zero ?_
  rintro _ ⟨z,_,⟨w,b,c,q⟩,f⟩
  exact nlt (later_hit a f c q) (llt (lo_le _) b)

end CohenInternal
