import CohenInternal.Tree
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

theorem bounded_crossings (v : Runs e (join V s) B) (rnd : MartinLof (jump (jump V)) s)
    (d : N M) (G : Real M) (l j : N M) :
    ∃ n, ∀ k, lo (account e d V B G l j (S k)) < n := by
  obtain ⟨n,g⟩ := summable (crossed_stages e d V G l j) (crossing_price e d V G l j) rnd
  refine ⟨n,fun k => (total _ _).resolve_left ?_⟩
  intro hit
  obtain ⟨h,a⟩ := crossed_of_hit v hit
  exact g _ (refl _) h a

theorem count_step (e d : N M) (V B G : Real M) (l j k : N M) :
    lo (account e d V B G l j k) ≤ lo (account e d V B G l j (S k)) := by
  rw [account_succ,advance]
  split <;> split <;> first | exact refl _ | rw [lo_cp]; first | exact refl _ | exact le_of_lt (next _)

theorem count_mono (e d : N M) (V B G : Real M) (l j : N M) (a : m ≤ k) :
    lo (account e d V B G l j m) ≤ lo (account e d V B G l j k) := by
  obtain ⟨q,rfl⟩ := apart a
  apply D.ind (r:=fun i => lo (account e d V B G l j m) ≤ lo (account e d V B G l j (plus m i))) _ _ _ q
  · exact (Num.const _).le ((accountD _ _ _ _ _ _ (RV.const _)
      ((Num.const _).add (Num.norm (IU823FO.V.root M)))).lo)
  · rw [p0];exact refl _
  intro i h
  rw [ps]
  exact ll h (count_step _ _ _ _ _ _ _ _)

theorem stable_count (v : Runs e (join V s) B) (rnd : MartinLof (jump (jump V)) s)
    (d : N M) (G : Real M) (l j : N M) :
    ∃ m p, ∀ k, m ≤ k → lo (account e d V B G l j k) = p := by
  obtain ⟨n,a⟩ := bounded_crossings v rnd d G l j
  let T (i : N M) := ∃ k, i ≤ lo (account e d V B G l j k)
  have b : Bounded T := by
    refine ⟨n,?_⟩
    rintro i ⟨k,h⟩
    exact llt (ll h (count_step _ _ _ _ _ _ _ _)) (a k)
  have q : LocalPred M T := by
    intro Γ C i h
    apply D.exN
    exact h.up.le (accountD _ _ _ _ _ _ (RV.const _) (Num.norm (IU823FO.V.last _))).lo
  obtain ⟨p,⟨m,t⟩,cap⟩ := max_index q ⟨0,zle _⟩ b
  exact ⟨m,p,fun k hk => anti ((total _ _).resolve_right (fun r => cap ⟨k,Sle.mpr r⟩))
    (ll t (count_mono _ _ _ _ _ _ _ hk))⟩

theorem no_sale (a : lo (account e d V B G l j k) = p)
    (b : lo (account e d V B G l j (S k)) = p)
    (g : hi (account e d V B G l j k) ≠ 0) :
    ¬ share e d V B G l k j := by
  intro r
  rw [account_succ,advance,ite_eq_right g,ite_eq_left r,lo_cp,a] at b
  have r := next p
  rw [b] at r
  exact ir _ r

theorem eventually_below (v : Runs e (join V s) B) (rnd : MartinLof (jump (jump V)) s)
    (a : ∀ m, ∃ k, m ≤ k ∧ ¬share e d V B G (S l) k j) :
    ∃ m, ∀ k, m ≤ k → ¬share e d V B G l k j := by
  obtain ⟨m,p,b⟩ := stable_count v rnd d G l j
  have u (k) (h : m ≤ k) := no_sale (b k h) (b _ (ll h (le_of_lt (next _))))
  obtain ⟨r,h,q⟩ := a m
  have holding : hi (account e d V B G l j (S r)) ≠ 0 := by
    rw [account_succ,advance]
    by_cases g : hi (account e d V B G l j r) = 0
    · rw [ite_eq_left g,ite_eq_right q,hi_cp];exact nz
    rw [ite_eq_right g,ite_eq_right (u _ h g)]
    exact g
  refine ⟨S r,?_⟩
  intro k hk
  have hl := ll h (le_of_lt (next _))
  apply u k (ll hl hk)
  obtain ⟨t,rfl⟩ := apart hk
  apply D.ind (r:=fun i => hi (account e d V B G l j (plus (S r) i)) ≠ 0) _ _ _ t
  · exact ((accountD _ _ _ _ _ _ (RV.const _)
      ((Num.const _).add (Num.norm (IU823FO.V.root M)))).hi.eq (Num.const 0)).neg
  · rwa [p0]
  intro i ih
  rw [ps,account_succ,advance,ite_eq_right ih,ite_eq_right (u _ (ll hl (leP _ _)) ih)]
  exact ih

/-- Native counterpart of the manuscript's eventual weak ratio bound. -/
def low (e d : N M) (V B G : Real M) (l j : N M) :=
  ∃ m, ∀ k, m ≤ k → small e d V B G l k j

theorem failure_low (v : Runs e (join V s) B) (rnd : MartinLof (jump (jump V)) s)
    (bad : ¬ TLe G (join (jump (jump V)) B)) (d l : N M) :
    ∃ j, ∀ j' ≥ j, low e d V B G l j' := by
  obtain ⟨j,w⟩ := failure_often (d:=d) v rnd bad (S l)
  refine ⟨j,fun j' h => ?_⟩
  obtain ⟨m,g⟩ := eventually_below v rnd (w j' h)
  exact ⟨m,fun k hk => small_of_not_share (g k hk)⟩

end CohenInternal
