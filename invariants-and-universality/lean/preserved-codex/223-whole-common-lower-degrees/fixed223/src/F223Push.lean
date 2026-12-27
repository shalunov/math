import F223Orthogonal
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding
variable {X Y' E' : N M → Prop} {i' j' a₀ b₀ l t₀ s : N M} {f g p q : Fn M}
variable {i₀ j₀ w₀ : N M} {P R : Real M → Prop}

theorem sign_push (h : Carries n a₀ w b) (r : Real M) :
    sign n w (motion a₀ r) ↔ sign n b r := by
  have d : IU821FO.Card (dot n b r) (count (dot n w (motion a₀ r))) := by
    have k := (jump_computable (bit r) a₀).1.1
    apply (dot_card _ _ _).map k
    · intro i j _ _ z
      have u := congrArg (backJump a₀) z
      rwa [(jump_inverses _ _).1,(jump_inverses _ _).1] at u
    intro i
    constructor
    · intro t
      refine ⟨_,⟨(carries_reverse h _).mp t.1,?_⟩,(jump_inverses _ _).2⟩
      rw [motion,reindex_bit k,(jump_inverses _ _).2,t.2]
    rintro ⟨j,t,rfl⟩
    exact ⟨(h j).mp t.1,(reindex_bit k r _).symm.trans t.2⟩
  rw [sign,sign,d.value]

theorem push_exists (h : tone n w) (d : ∀ i, On n w i → jump a₀ i < n) :
    ∃ v, tone n v ∧ Carries n a₀ w v := by
  let f := Reindex (backJump a₀) (clip n (unword w))
  have c : Carries n a₀ w (Cyl f n) := by
    intro i
    have u (p : jump a₀ i < n) :
        bit (unword (Cyl f n)) (jump a₀ i) = (if i < n then bit (unword w) i else 0) := by
      rw [←agreeCyl (unword_cyl _) _ p]
      unfold f
      rw [reindex_bit (jump_computable (bit f) _).2.1,(jump_inverses _ _).1,clip_bit]
    constructor
    · exact fun r => ⟨d i r,by rw [u (d i r),ite_eq_left r.1,r.2]⟩
    intro r
    have g := (u r.1).symm.trans r.2
    split at g
    next v => exact ⟨v,g⟩
    exact (nz g.symm).elim
  obtain ⟨i,u⟩ := h.2
  exact ⟨_,⟨⟨_,rfl⟩,_,(c i).mp u⟩,c⟩

theorem invisible_flip (e : ¬jump a₀ i₀ < n)
    (h : Local n (fun r => P (motion a₀ r))) (a : P x) : P (addBits x (singleBit i₀)) := by
  let r := Reindex (backJump a₀) x
  let t := addBits x (singleBit i₀)
  let s := Reindex (backJump a₀) t
  have d := (jump_computable (bit x) a₀).2.1
  have k (u : Real M) : motion a₀ (Reindex (backJump a₀) u) = u := by
    apply Real.by_bit
    intro j
    rw [motion,reindex_bit (jump_computable (bit x) a₀).1.1,reindex_bit d,(jump_inverses _ _).1]
  have v : Agree r s n := by
    intro i b
    have y : backJump a₀ i ≠ i₀ := by
      intro l
      exact e (by rw [←l,(jump_inverses _ _).2]; exact b)
    unfold r s t
    rw [reindex_bit d,reindex_bit d]
    exact (zero_bit (x:=x) (by rw [singleBit_bit,ite_eq_right y])).symm
  have z : P (motion a₀ s) := h r s v (by change P (motion a₀ r); unfold r; rwa [k])
  unfold s at z
  rwa [k] at z

def factor (n : N M) (X : N M → Prop) (w : N M) (p : Prop) :=
  count (side X (fun j => sign n w (unword j)) p)

theorem unsupported_balanced (d : Region M P) (p : Local n P)
    (e : Local n (fun r => P (motion a₀ r))) (u : tone n w)
    (k : ¬ ∃ b, tone n b ∧ Carries n a₀ w b) :
    factor n (slice P n) w True = factor n (slice P n) w False := by
  have q := fun t => k (push_exists u t)
  obtain ⟨i,h⟩ := not_forall.mp q
  have f : On n w i := byContradiction (fun v => h (fun r => (v r).elim))
  have l : ¬jump a₀ i < n := fun r => h (fun _ => r)
  apply balanced (slice_local d _) (size_card d _).bounded
    (fun i => signD n (Num.const _) (unwordD i)) (twist_in n i)
  · exact fun j g => ⟨_,rfl,invisible_flip l e (at_word g p)⟩
  · exact fun _ _ a b => twist_inj (hitLevel a) (hitLevel b)
  intro j _
  rw [sign_swap,sign_swap n w j]
  exact twist_sign f.1 j f.2

end IU223FO.Fixed
