import IU8101Witness

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace Category
variable {X Dm C R E W O U L x y z t : M.obj} {h n m : N M}
open ProductSpace

variable {P : M.obj → Prop} {W' O' L' : M.obj}
def Lift (M : Model.{u}) (X E : M.obj) (P : M.obj → Prop) (x : M.obj) :=
  P (q M X E M.omega x)

theorem outside {B : ProductSpace M} (p : B.Valid) (u : B.Small P) :
    ∃ z, M.mem z B.Y ∧ ¬ P z := by
  apply byContradiction
  intro k
  apply p.baire 0
  exact u.mono (fun x hx _ => not_not.mp fun l => k ⟨x,hx,l⟩)

theorem realize (ad : AD M) (p : CBER M X Dm C R E)
    (w : Witness M X Dm C W O L (Lift M X E P))
    (ht : M.mem t (Q M X E M.omega)) (k : Passes M X Dm C E W L h t)
    (a : Admits M X Dm C E W h (rest M (initial M h.v) t)) : P t := by
  obtain ⟨r,v,e,u⟩ := a
  obtain ⟨z,b,g,l,_⟩ := continue_prefix ad p w.1 w.2.1 ht k v e u
  have j := w.2.2.1 z b l
  unfold Lift at j
  rwa [g] at j

theorem opposite (ad : AD M) (p : CBER M X Dm C R E) (e : TailErgodic M X Dm E h)
    (w : Witness M X Dm C W O L (Lift M X E P))
    (w' : Witness M X Dm C W' O' L' (Lift M X E (fun t => ¬ P t)))
    (a : Admits M X Dm C E W h t) (b : Admits M X Dm C E W' h t) : False := by
  obtain ⟨x,hx,g,ax⟩ := a
  have a₀ := failed_tail ad p w.1 w.2.1 e hx
  have b₀ := failed_tail ad p w'.1 w'.2.1 e hx
  have s := full_split p.codes (split_tail h)
  obtain ⟨y,hy,k⟩ := outside s.second (a₀.union b₀)
  have ht := q_mem (E:=E) (join_product (split_tail h) hx hy).1
  have t₀ := (join_quotient (split_tail h) hx hy E).1.trans g
  exact (realize ad p w' ht (not_not.mp fun f => k (.inr f)) (t₀.symm ▸ b))
    (realize ad p w ht (not_not.mp fun f => k (.inl f)) (t₀.symm ▸ ⟨x,hx,g,ax⟩))

theorem neither (ad : AD M) (p : CBER M X Dm C R E) (h : N M)
    (w : Witness M X Dm C W O L (Lift M X E P))
    (w' : Witness M X Dm C W' O' L' (Lift M X E (fun t => ¬ P t))) :
    Meager M X Dm C (initial M h.v) (fun x =>
      ¬ Admits M X Dm C E W h (q M X E (initial M h.v) x) ∧
      ¬ Admits M X Dm C E W' h (q M X E (initial M h.v) x)) := by
  let B := full M X Dm C
  have s := full_split p.codes (split_tail h)
  have a := s.small_sections ad w.2.2.2
  have b := s.small_sections ad w'.2.2.2
  apply (a.union b).mono
  rintro x hx ⟨v,u⟩
  have k : ¬ Good M X Dm C W h x := fun m => v ⟨x,hx,rfl,m⟩
  have k' : ¬ Good M X Dm C W' h x := fun m => u ⟨x,hx,rfl,m⟩
  have c := not_not.mp k
  have c' := not_not.mp k'
  apply byContradiction
  intro z
  have t := not_or.mp z
  have l := not_not.mp t.1
  have l' := not_not.mp t.2
  obtain ⟨y,_,j⟩ := outside s.second ((c.union c').union (l.union l'))
  have f := not_or.mp j
  let r := B.merge (initial M h.v) x y
  by_cases m : Lift M X E P r
  · exact f.2 (.inl ⟨m,fun q => f.1 (.inl q)⟩)
  exact f.2 (.inr ⟨m,fun q => f.1 (.inr q)⟩)

theorem admits_small (ad : AD M) (p : CBER M X Dm C R E) (e : TailErgodic M X Dm E h)
    (w : Witness M X Dm C W O L (Lift M X E P))
    (t : Meager M X Dm C M.omega (Lift M X E P)) :
    Meager M X Dm C (initial M h.v) (fun x =>
      Admits M X Dm C E W h (q M X E (initial M h.v) x)) := by
  have s := full_split p.codes (split_tail h)
  apply (s.small_sections ad t).mono
  intro x hx a l
  have g := failed_tail ad p w.1 w.2.1 e hx
  obtain ⟨y,hy,k⟩ := outside s.second (g.union l)
  have ht := q_mem (E:=E) (join_product (split_tail h) hx hy).1
  have u := (join_quotient (split_tail h) hx hy E).1
  have b := realize ad p w ht (not_not.mp fun f => k (.inl f)) (by rw [u]; exact a)
  apply k
  right
  unfold Lift
  rwa [full_merge]
end Category
end IU8101.FO
