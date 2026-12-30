import FirstJump.Prescribed.Jump
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Prescribed.Internal
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {o a c : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {P Q : N M → Prop}

open IU8114.Finite

theorem lo_le (t : N M) : lo t ≤ t := by
  have h := (pick_iff (0 : N M) (fun a => ∃ b, cp a b = t) (lo t)).mp rfl
  rcases h with ⟨⟨b,l⟩,_⟩|⟨p,_⟩
  · exact ll (cpL _ _) (.inl l)
  rw [p]
  exact zle _

theorem hi_le (t : N M) : hi t ≤ t := by
  have h := (pick_iff (0 : N M) (fun b => ∃ a, cp a b = t) (hi t)).mp rfl
  rcases h with ⟨⟨a,l⟩,_⟩|⟨p,_⟩
  · exact ll (cpR _ _) (.inl l)
  rw [p]
  exact zle _

theorem hi_lt (l : lo e ≠ 0) : hi e < e := by
  have h := (pick_iff (0 : N M) (fun a => ∃ b, cp a b = e) (lo e)).mp rfl
  rcases h with ⟨⟨b,g⟩,_⟩|⟨p,_⟩
  · have r : 0 < lo e := (zle (lo e)).resolve_left (Ne.symm l)
    have a := strictR b r
    rw [p0,comm] at a
    have z : b < cp (lo e) b := tll a (ll (leT _) (leP _ _))
    have v : hi e = b := by rw [← g,hi_cp]
    rw [v]
    exact tll z (.inl g)
  exact (l p).elim

def UniqueAt (b : Real M) (e i : N M) := ∀ u v, Out b e i u → Out b e i v → u = v

theorem uniqueD {I J : Γ → N M} (b : Real M) (a : Num A I) (c : Num A J) :
    D A (fun z => UniqueAt b (I z) (J z)) := by
  apply D.allN; apply D.allN
  let u := (Num.norm (V.last A)).up
  let v := Num.norm (V.last A.up)
  exact (outD b a.up.up c.up.up u).imp ((outD b a.up.up c.up.up v).imp (u.eq v))

theorem unique_step (b : Real M) (e i : N M)
    (sub : ∀ d, d < e → ∀ j, UniqueAt b d j)
    (rec : ∀ j, hi j < hi i → UniqueAt b e j) : UniqueAt b e i := by
  rintro u v ⟨s,a,r⟩ ⟨t,c,p⟩
  have l := a e i u r
  have h := c e i v p
  unfold Rule at l h
  dsimp only at l h
  by_cases z : lo e = 0
  · rw [ite_eq_left z] at l h
    exact l.trans h.symm
  rw [ite_eq_right z] at l h
  have ra := sub (lo (hi e)) (llt (lo_le _) (hi_lt z))
  have rb := sub (lo (hi (hi e))) (llt (ll (lo_le _) (hi_le _)) (hi_lt z))
  have rc := sub (hi (hi (hi e))) (llt (ll (hi_le _) (hi_le _)) (hi_lt z))
  split at l <;> rename_i z₁
  · rw [ite_eq_left z₁] at h; exact l.trans h.symm
  rw [ite_eq_right z₁] at h
  split at l <;> rename_i z₂
  · rw [ite_eq_left z₂] at h; exact l.trans h.symm
  rw [ite_eq_right z₂] at h
  split at l <;> rename_i z₃
  · rw [ite_eq_left z₃] at h
    obtain ⟨x,k,rfl⟩ := l
    obtain ⟨y,o,rfl⟩ := h
    exact congrArg S (ra _ _ _ ⟨_,a,k⟩ ⟨_,c,o⟩)
  rw [ite_eq_right z₃] at h
  split at l <;> rename_i z₄
  · rw [ite_eq_left z₄] at h
    obtain ⟨x,k,rfl⟩ := l
    obtain ⟨y,o,rfl⟩ := h
    exact congrArg lo (ra _ _ _ ⟨_,a,k⟩ ⟨_,c,o⟩)
  rw [ite_eq_right z₄] at h
  split at l <;> rename_i z₅
  · rw [ite_eq_left z₅] at h
    obtain ⟨x,k,rfl⟩ := l
    obtain ⟨y,o,rfl⟩ := h
    exact congrArg hi (ra _ _ _ ⟨_,a,k⟩ ⟨_,c,o⟩)
  rw [ite_eq_right z₅] at h
  split at l <;> rename_i z₆
  · rw [ite_eq_left z₆] at h
    obtain ⟨x,k,k'⟩ := l
    obtain ⟨y,o,o'⟩ := h
    obtain rfl := rb _ _ _ ⟨_,a,k⟩ ⟨_,c,o⟩
    exact ra _ _ _ ⟨_,a,k'⟩ ⟨_,c,o'⟩
  rw [ite_eq_right z₆] at h
  split at l <;> rename_i z₇
  · rw [ite_eq_left z₇] at h
    obtain ⟨x,k,y,o,rfl⟩ := l
    obtain ⟨w,k',q,o',rfl⟩ := h
    rw [ra _ _ _ ⟨_,a,k⟩ ⟨_,c,k'⟩,rb _ _ _ ⟨_,a,o⟩ ⟨_,c,o'⟩]
  rw [ite_eq_right z₇] at h
  split at l <;> rename_i z₈
  · rw [ite_eq_left z₈] at h
    split at l <;> rename_i q
    · rw [ite_eq_left q] at h
      exact ra _ _ _ ⟨_,a,l⟩ ⟨_,c,h⟩
    rw [ite_eq_right q] at h
    obtain ⟨x,k,k'⟩ := l
    obtain ⟨y,o,o'⟩ := h
    have j : hi (cp (lo i) (pred (hi i))) < hi i := by
      rw [hi_cp]
      obtain ⟨w,d⟩ := (casesN (hi i)).resolve_left q
      rw [d,pred_s]
      exact next _
    obtain rfl := rec _ j _ _ ⟨_,a,k⟩ ⟨_,c,o⟩
    exact rb _ _ _ ⟨_,a,k'⟩ ⟨_,c,o'⟩
  rw [ite_eq_right z₈] at h
  split at l <;> rename_i z₉
  · rw [ite_eq_left z₉] at h
    rcases total u v with (rfl|e')|e'
    · rfl
    · obtain ⟨w,j,m⟩ := h.2 _ e'
      exact (m (ra _ _ _ ⟨_,c,j⟩ ⟨_,a,l.1⟩)).elim
    obtain ⟨w,j,m⟩ := l.2 _ e'
    exact (m (ra _ _ _ ⟨_,a,j⟩ ⟨_,c,h.1⟩)).elim
  rw [ite_eq_right z₉] at h
  obtain ⟨x,k,k'⟩ := l
  obtain ⟨y,o,o'⟩ := h
  obtain rfl := ra _ _ _ ⟨_,a,k⟩ ⟨_,c,o⟩
  split at k' <;> rename_i u'
  · rw [ite_eq_left u'] at o'
    exact rb _ _ _ ⟨_,a,k'⟩ ⟨_,c,o'⟩
  rw [ite_eq_right u'] at o'
  exact rc _ _ _ ⟨_,a,k'⟩ ⟨_,c,o'⟩

theorem row_unique (b : Real M) (e i : N M) : UniqueAt b e i := by
  suffices ∀ d, d < S e → ∀ i, UniqueAt b d i from this e (next _) i
  apply D.ind (r:=fun n => ∀ d, d < n → ∀ i, UniqueAt b d i) _ _ _ (S e)
  · apply D.allN
    let n := (Num.norm (V.root M)).up
    let d := Num.norm (V.last (base M))
    apply D.imp (d.lt n)
    apply D.allN
    exact uniqueD b d.up (Num.norm (V.last (base M).up))
  · exact fun _ l => (lt0 _ l).elim
  intro n ih d l
  rcases ltS.mp l with rfl|h
  · intro j
    suffices ∀ k, hi k < S (hi j) → UniqueAt b d k from this _ (next _)
    apply D.ind (r:=fun n => ∀ k, hi k < n → UniqueAt b d k) _ _ _ (S (hi j))
    · apply D.allN
      let k := Num.norm (V.last (base M))
      exact (k.hi.lt (Num.norm (V.root M)).up).imp (uniqueD b (Num.const _) k)
    · exact fun _ l => (lt0 _ l).elim
    intro k h i t
    exact unique_step b d i ih fun j u => h j (tll u (ltS.mp t))
  exact ih _ h

end FirstJump.Prescribed.Internal
