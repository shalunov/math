import CohenInternal.Crossing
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

theorem trial_parent (a : Agree B y k) (g : trial e V y (S k) h s) : trial e V B k h s :=
  writes.change (k:=k) (fun i r => g i (trans r (next _))) (flip a)

theorem trial_sep (z : bit x k = 0) (o : bit y k = 1)
    (a : trial e V x (S k) h s) (b : trial e V y (S k) h s) : False :=
  nz (o.symm.trans ((out_definite (b _ (next _)) (a _ (next _))).trans z))

theorem trial_child (a : Agree B x k) (g : trial e V B k h s)
    (q : k < m) (wrote : trial e V y m h s) (eq : bit x k = bit y k) :
    trial e V x (S k) h s := by
  intro i hi
  rcases ltS.mp hi with rfl|u
  · rw [eq];exact wrote _ q
  rw [← a _ u];exact g _ u

theorem cash_children (e d : N M) (V G : Real M) (l j p t : N M)
    (ax : Agree B x k) (ay : Agree B y k) (z : bit x k = 0) (o : bit y k = 1) :
    plus (cash e d V x G l (S k) j p t) (cash e d V y G l (S k) j p t) ≤
      cash e d V B G l k j p t := by
  let U := stake e d V x G (S k) j p t
  let W := stake e d V y G (S k) j p t
  let D r := U r ∨ W r
  have u : Region M U := stakeR _ _ _ _ _ _ _ _ _
  have w : Region M W := stakeR _ _ _ _ _ _ _ _ _
  have r : Region M D := fun a => (u a).or (w a)
  have eq : size D t = plus (size U t) (size W t) :=
    size_add u w (stakeL _ _ _ _ _ _ _ _ _) (fun _ a b => trial_sep z o a.1 b.1) (fun _ => Iff.rfl)
  unfold cash
  rw [← stretch_add,← eq]
  apply stretch_mono
  apply size_mono r (stakeR _ _ _ _ _ _ _ _ _)
  rintro _ (a|a)
  · exact ⟨trial_parent ax a.1,a.2⟩
  exact ⟨trial_parent ay a.1,a.2⟩

theorem portion_split (g : clear e d V B G l j n k)
    (a : lo (account e d V B G l j (S k)) < n)
    (ax : Agree B x k) (ay : Agree B y k) (z : bit x k = 0) (o : bit y k = 1) (h : N M) :
    size (portion e d V B G l j n h k) h =
      plus (size (portion e d V x G l j n h (S k)) h) (size (portion e d V y G l j n h (S k)) h) := by
  apply size_add (portionR _ _ _ _ _ _ _ _ _ _) (portionR _ _ _ _ _ _ _ _ _ _)
    (portionL _ _ _ _ _ _ _ _ _ _) (fun _ p q => trial_sep z o p.2 q.2)
  intro s
  constructor
  · rintro ⟨u,f⟩
    obtain ⟨w,b,c,q⟩ := u
    have lt : k < lo w := by
      rcases later_hit g f c q with eq|lt
      · rw [← eq] at c q
        have r : Agree B (sample w) k := fun i b => out_definite (f _ b) (c _ b)
        rw [← account_agree e d V G l j r] at q
        exact (nlt q a).elim
      exact lt
    have bitw : bit (sample w) k = 0 ∨ bit (sample w) k = 1 := by unfold bit; split <;> simp
    rcases bitw with bw|bw
    · exact .inl ⟨⟨w,b,c,q⟩,trial_child ax f lt c (z.trans bw.symm)⟩
    exact .inr ⟨⟨w,b,c,q⟩,trial_child ay f lt c (o.trans bw.symm)⟩
  rintro (⟨v,r⟩|⟨v,r⟩)
  · exact ⟨v,trial_parent ax r⟩
  exact ⟨v,trial_parent ay r⟩

variable {u v₀ : N M}

theorem paidAt.fork (ax : Agree B x k) (ay : Agree B y k) (z : bit x k = 0) (o : bit y k = 1)
    (a : paidAt e d V x G l (S k) j p h u) (b : paidAt e d V y G l (S k) j p h v₀) :
    paidAt e d V B G l k j p h (plus u v₀) := by
  obtain ⟨i,r⟩ := a
  obtain ⟨t,s⟩ := b
  refine ⟨plus i t,?_⟩
  rw [stretch_add]
  apply ll (sum_mono (paidAt.later r (leP _ _)) (paidAt.later s (leQ _ _)))
  rw [← stretch_add]
  exact stretch_mono _ (cash_children _ _ _ _ _ _ _ _ ax ay z o)

theorem exponent_le (u : N M) (h : m ≤ n) : stretch u m ≤ stretch u n := by
  obtain ⟨r,rfl⟩ := apart h
  rw [stretch_assoc]
  exact Reading.stretch_ge _ _

theorem paidAt.hit (g : clear e d V B G l j n k)
    (a : n ≤ lo (account e d V B G l j (S k))) (h : N M) :
    paidAt e d V B G l k j (account e d V B G l j (S k)) h
      (stretch (size (portion e d V B G l j n h k) h) n) := by
  have r : hi (account e d V B G l j (S k)) = 0 := by
    have w := g k (refl _)
    rw [account_succ,advance] at a ⊢
    split at a <;> split at a <;> simp_all only [ite_true,ite_false,lo_cp,hi_cp] <;> exact (nlt a w).elim
  refine ⟨h,stretch_mono h ?_⟩
  rw [flat _ _ _ _ _ _ _ _ _ r]
  exact ll (exponent_le _ a) (stretch_mono _ (size_mono
    (portionR _ _ _ _ _ _ _ _ _ _) (trialR _ _ _ _ _) h fun _ p => p.2))

end CohenInternal
