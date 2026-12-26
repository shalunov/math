import CondScore

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 12000000
noncomputable section
local infixl:65 " ⊞ " => h.stakeAdd
local infix:50 " ≼ " => stakeLe
local infix:50 " ≺ " => stakeLt
local notation "Z" => h.bz
local notation "S" => h.bs
variable {a b c d e f g i j k l n m z p q r s t u v w x y : BN M}
local infixl:70 " ⊠ " => h.vmul
local instance : Std.Associative h.stakeAdd := ⟨h.st_assoc⟩
local instance : Std.Commutative h.stakeAdd := ⟨h.st_comm⟩
local instance : Std.Associative h.vmul := ⟨h.vm_assoc⟩
local instance : Std.Commutative h.vmul := ⟨h.vm_comm⟩
local instance : Trans (stakeLe (M:=M)) (stakeLe (M:=M)) (stakeLe (M:=M)) := ⟨st_trans⟩
variable {A B C D F G H I K L O Q R X Y U W J T P E' Z' : V}
include h


variable {i' j' m' n' x' y' z' u' v' : V}

def CApprox (D C : V) (a b : BN M) :=
  ∀ X Y, CPieces M D C X Y →
    (∀ i : BN M, a = S i → h.CLe i X (S b) Y) ∧
    (∀ j : BN M, b = S j → h.CLe j Y (S a) X)

theorem cc_eventual (ready : h.CReady) (f : h.TapeLusin W F)
    (e : ∀ m x, M.E m M.N → M.E x W → (M.App P m x ↔ ¬ M.App L m x))
    (l : h.CChart F W L T) (r : h.CChart F W P U) (s : h.CScore W T R)
    (hm : M.E m' M.N) (d : CEvent M W L m' D) (hx : M.E x' W)
    (clean : ∀ i j, M.E i M.N → M.E j M.N → CNoCross M T U m' i j x')
    (eq : b ⊞ a = t) (score : M.App R (M.op (M.op m' t.val) x') b.val) :
    ∃ p, M.E p M.N ∧ ∀ n C, M.E n M.N → M.Sub p n → CCell M F W m' n x' C →
      h.CApprox D C a b := by
  obtain ⟨B,c⟩ := h.cc_event W P m'
  have ub (i : BN M) (ai : a = S i) : h.CAvoid F W m' B x' (S b) i := by
    subst a
    exact h.cc_avoid f r hm c hx (fun v => clean _ _ i.property b.property
      ⟨h.cc_high s eq score,v⟩)
  have lb (j : BN M) (bj : b = S j) : h.CAvoid F W m' D x' (S a) j := by
    subst b
    exact h.cc_avoid f l hm d hx (h.cc_low s eq score)
  have time (Z' : V) (a b : BN M)
      (ev : ∀ i, a = S i → h.CAvoid F W m' Z' x' (S b) i) :
      ∃ p, M.E p M.N ∧ ∀ n C, M.E n M.N → M.Sub p n → CCell M F W m' n x' C →
        ∀ i, a = S i → ¬ h.CSign Z' C (S b) i := by
    by_cases ex : ∃ i, a = S i
    · obtain ⟨i,ai⟩ := ex
      obtain ⟨p,hp,w⟩ := ev i ai
      refine ⟨p,hp,?_⟩
      intro n C hn pn cell j aj
      have eq : i = j := h.st_antisymm
        (h.st_ss.mp (by rw [← ai,← aj];exact fun _ v => v))
        (h.st_ss.mp (by rw [← aj,← ai];exact fun _ v => v))
      rw [← eq]
      exact w _ _ hn pn cell
    exact ⟨_,h.ind.1,fun _ _ _ _ _ i ai => (ex ⟨i,ai⟩).elim⟩
  obtain ⟨p,hp,w⟩ := time B a b ub
  obtain ⟨q,hq,v⟩ := time D b a lb
  obtain ⟨j,hj,pj,qj⟩ := h.take_max hp hq
  refine ⟨j,hj,?_⟩
  intro n C hn jn cell X Y pxy
  have sw : M.Sub C W := fun _ z => ((cell _).mp z).1
  have sx : M.Sub X h.tape := fun _ z => f.sub _ (sw _ ((pxy.1 _).mp z).1)
  have sy : M.Sub Y h.tape := fun _ z => f.sub _ (sw _ ((pxy.2 _).mp z).1)
  constructor
  · intro i ai
    apply h.cc_reverse ready sy sx
    intro cmp
    exact w n C hn (fun _ z => jn _ (pj _ z)) cell i ai
      ((h.cc_sign_iff (cc_opposite pxy sw (cc_events e hm d c))).mpr cmp)
  intro i bi
  apply h.cc_reverse ready sx sy
  intro cmp
  exact v n C hn (fun _ z => jn _ (qj _ z)) cell i bi ((h.cc_sign_iff pxy).mpr cmp)

structure CForecast (F W L R K : V) : Prop where
  score : M.IsFun R (h.prod (h.prod M.N M.N) W) M.N
  good : M.Sub K W
  full : h.TapeFull (fun x => M.E x K)
  grid : ∀ m, M.E m M.N → ∀ t : BN M, ∀ x, M.E x W →
    ∃ a b : BN M, b ⊞ a = t ∧ M.App R (M.op (M.op m t.val) x) b.val
  bands : ∀ m, M.E m M.N → ∀ t b : BN M,
    ∃ H, CMeas M F W m H ∧ ∀ x, M.E x H ↔ M.E x W ∧ M.App R (M.op (M.op m t.val) x) b.val
  calibrated : ∀ m D, M.E m M.N → CEvent M W L m D → ∀ t a b : BN M, b ⊞ a = t →
    ∀ C, CMeas M F W m C → (∀ x, M.E x C → M.App R (M.op (M.op m t.val) x) b.val) →
      h.CBracket D C a b
  converges : ∀ x m D, M.E x K → M.E m M.N → CEvent M W L m D →
    ∀ t a b : BN M, b ⊞ a = t → M.App R (M.op (M.op m t.val) x) b.val →
      ∃ p, M.E p M.N ∧ ∀ n C, M.E n M.N → M.Sub p n → CCell M F W m n x C →
        h.CApprox D C a b


end
end IU872.ZF.Ops.Model

namespace IU872.ZF.ZFAD
universe u
open Ops.Model

theorem conditional_grid {V : Type u} {E : V → V → Prop} (z : ZFAD E) {F W : V}
    (f : z.model.TapeLusin W F) (L : V) :
    ∃ R K, z.model.CForecast F W L R K := by
  let h := z.model
  obtain ⟨P,e⟩ := h.cc_complement W L
  obtain ⟨T,l⟩ := h.cc_chart z.comparison_ready f L
  obtain ⟨U,r⟩ := h.cc_chart z.comparison_ready f P
  obtain ⟨K,kw,full,clean⟩ := z.cc_full_set f e l r
  obtain ⟨R,s⟩ := h.cc_score W T
  refine ⟨R,K,s.1,kw,full,fun _ hm t _ hx => h.cc_grid s hm t hx,
    fun _ hm => h.cc_band f l s hm,?_,?_⟩
  · exact fun _ _ hm d _ _ _ eq _ c app => h.cc_calibrated_grid l s hm d eq c app
  intro x m D xk hm d t a b eq app
  exact h.cc_eventual z.comparison_ready f e l r s hm d (kw _ xk)
    (fun i j => clean x m i j xk hm) eq app

end IU872.ZF.ZFAD
