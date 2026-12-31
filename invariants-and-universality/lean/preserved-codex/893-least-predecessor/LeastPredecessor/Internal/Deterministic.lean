import LeastPredecessor.Internal.Search
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {e u p : N M}

theorem hi_bound (i : N M) : hi i ≤ i := by
  have e := (pick_iff (0 : N M) (fun a => ∃ b, cp b a = i) (hi i)).mp rfl
  rcases e with ⟨⟨b,l⟩,_⟩|⟨p,_⟩
  · exact ll (cpR b _) (.inl l)
  rw [p];exact zle _

theorem hi_lower (h : lo i ≠ 0) : hi i < i := by
  have e := (pick_iff (0 : N M) (fun a => ∃ b, cp a b = i) (lo i)).mp rfl
  rcases e with ⟨⟨b,l⟩,_⟩|⟨p,_⟩
  · have a : 0 < lo i := (zle _).resolve_left fun q => h q.symm
    rw [←l,hi_cp]
    have lt : b < plus (lo i) b := by
      rw [comm]
      simpa only [p0] using strictR b a
    exact tll lt (ll (leT _) (leP _ _))
  exact (h p).elim

def conflict (x : Real M) (e n : N M) :=
  ∃ i u v, hi i = n ∧ Out x e i u ∧ Out x e i v ∧ u ≠ v

theorem conflictD {a b : Γ → N M} (x : Real M) (ha : Num C a) (hb : Num C b) :
    D C (fun z => conflict x (a z) (b z)) := by
  apply D.exN
  apply D.exN
  apply D.exN
  let i := (Num.norm (IU823FO.V.last C)).up.up
  let u := (Num.norm (IU823FO.V.last C.up)).up
  let v := Num.norm (IU823FO.V.last C.up.up)
  exact (i.hi.eq hb.up.up.up).and ((outD x ha.up.up.up i u).and
    ((outD x ha.up.up.up i v).and (u.eq v).neg))

/-- Determinacy of the finite evaluator on arbitrary tapes. No totality
    assumption, even for the recursive instruction or unbounded search. -/
theorem out_deterministic (hu : Out x e i u) (hv : Out x e i v) : u = v := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨a,⟨b,hb⟩,lower⟩ := Machine.least (P:=fun a => ∃ b, conflict x a b)
    (D.exN (conflictD x (Num.norm (IU823FO.V.root M)).up (Num.norm (IU823FO.V.last _))))
    ⟨e,hi i,i,u,v,rfl,hu,hv,ne⟩
  obtain ⟨n,⟨j,p,q,rfl,⟨t,ht,rt⟩,⟨s,hs,rs⟩,bad⟩,smaller⟩ :=
    Machine.least (P:=conflict x a) (conflictD x (Num.const _) (Num.norm (IU823FO.V.root M))) ⟨_,hb⟩
  have low {f i u v : N M} (h : f < a) (z : Row t f i u) (w : Row s f i v) : u = v :=
    Classical.byContradiction fun ne => lower f h ⟨hi i,i,u,v,rfl,⟨t,ht,z⟩,⟨s,hs,w⟩,ne⟩
  have recu {i u v : N M} (h : hi i < hi j) (z : Row t a i u) (w : Row s a i v) : u = v :=
    Classical.byContradiction fun ne => smaller _ h ⟨i,u,v,rfl,⟨t,ht,z⟩,⟨s,hs,w⟩,ne⟩
  have r := ht a j p rt
  have z := hs a j q rs
  unfold Rule at r z
  dsimp only at r z
  by_cases h : lo a = 0
  · simp only [h,ite_true] at r z
    exact bad (r.trans z.symm)
  have ha := hi_lower h
  have h₁ := llt (lo_le _) ha
  have h₂ := llt (lo_le _) (llt (hi_bound _) ha)
  have h₃ := llt (hi_bound _) (llt (hi_bound _) ha)
  rw [ite_eq_right h] at r z
  split at r <;> rename_i h
  · rw [ite_eq_left h] at z
    exact bad (r.trans z.symm)
  rw [ite_eq_right h] at z
  split at r <;> rename_i h
  · rw [ite_eq_left h] at z
    exact bad (r.trans z.symm)
  rw [ite_eq_right h] at z
  split at r <;> rename_i h
  · rw [ite_eq_left h] at z
    obtain ⟨u,m,rfl⟩ := r
    obtain ⟨v,n,rfl⟩ := z
    exact bad (congrArg S (low h₁ m n))
  rw [ite_eq_right h] at z
  split at r <;> rename_i h
  · rw [ite_eq_left h] at z
    obtain ⟨u,m,rfl⟩ := r
    obtain ⟨v,n,rfl⟩ := z
    exact bad (congrArg lo (low h₁ m n))
  rw [ite_eq_right h] at z
  split at r <;> rename_i h
  · rw [ite_eq_left h] at z
    obtain ⟨u,m,rfl⟩ := r
    obtain ⟨v,n,rfl⟩ := z
    exact bad (congrArg hi (low h₁ m n))
  rw [ite_eq_right h] at z
  split at r <;> rename_i h
  · rw [ite_eq_left h] at z
    obtain ⟨u,m,l⟩ := r
    obtain ⟨v,n,k⟩ := z
    cases low h₂ m n
    exact bad (low h₁ l k)
  rw [ite_eq_right h] at z
  split at r <;> rename_i h
  · rw [ite_eq_left h] at z
    obtain ⟨u,m,v,n,rfl⟩ := r
    obtain ⟨u',m',v',n',rfl⟩ := z
    apply bad
    rw [low h₁ m m',low h₂ n n']
  rw [ite_eq_right h] at z
  split at r <;> rename_i h
  · rw [ite_eq_left h] at z
    split at r <;> rename_i k
    · rw [ite_eq_left k] at z
      exact bad (low h₁ r z)
    rw [ite_eq_right k] at z
    obtain ⟨u,m,l⟩ := r
    obtain ⟨v,n,w⟩ := z
    have lt : hi (cp (lo j) (pred (hi j))) < hi j := by
      rw [hi_cp]
      rcases casesN (hi j) with g|⟨i,g⟩
      · exact (k g).elim
      rw [g,pred_s]
      exact next _
    cases recu lt m n
    exact bad (low h₂ l w)
  rw [ite_eq_right h] at z
  split at r <;> rename_i h
  · rw [ite_eq_left h] at z
    rcases total p q with t|t
    · rcases t with eq|t
      · exact bad eq
      obtain ⟨v,w,k⟩ := z.2 p t
      exact k (low h₁ r.1 w).symm
    obtain ⟨v,w,k⟩ := r.2 q t
    exact k (low h₁ w z.1)
  rw [ite_eq_right h] at z
  obtain ⟨u,m,l⟩ := r
  obtain ⟨v,n,w⟩ := z
  cases low h₁ m n
  by_cases k : u = 0
  · rw [ite_eq_left k] at l w
    exact bad (low h₂ l w)
  rw [ite_eq_right k] at l w
  exact bad (low h₃ l w)

theorem out_definite (u : out e x n i v) (p : out e x m i w) : v = w := by
  obtain ⟨_,_,a,b⟩ := u
  obtain ⟨_,_,c,d⟩ := p
  exact out_deterministic (x:=x) (e:=e) (i:=i) ⟨_,a,b⟩ ⟨_,c,d⟩

end LeastPredecessor.Internal
