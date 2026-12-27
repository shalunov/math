import F223Power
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
variable {Z Z' : N M → Prop} {A₁ B₁ C₁ : N M → N M → Prop}

def pool (n k a : N M) (X Y : N M → Prop) :=
  points (grid X Y) (workAt n k (coeff n X Y) a)
def debit (n k a : N M) (X Y : N M → Prop) (w i : N M) :=
  pool n k a X Y i ∧ ((lo i = 0 ∧ ¬tone n w) ∨ (lo i = 1 ∧ lo (lo (hi i)) = w))

theorem pool_fin (n k a : N M) (x : finite X) (y : finite Y') : finite (pool n k a X Y') := by
  have g := grid_fin x y
  have z := workAt_fin n k a (coeff_in n x y)
  exact ⟨fun i => ((i.lo.eq (Num.const _)).and (g.1 i.hi)).or
    ((i.lo.eq (Num.const _)).and (z.1 i.hi)),
    (points_card (finite_card g) (finite_card z)).bounded⟩

theorem debitD (n k a : N M) (x : finite X) (y : finite Y') : SeqDef M (debit n k a X Y') :=
  fun w i => ((pool_fin n k a x y).1 i).and
    (((i.lo.eq (Num.const _)).and (toneD n w).neg).or
      ((i.lo.eq (Num.const _)).and (i.hi.lo.lo.eq w)))

theorem debit_fin (n k a w : N M) (x : finite X) (y : finite Y') : finite (debit n k a X Y' w) :=
  section_fin (pool_fin n k a x y) (fun i => debitD n k a x y (Num.const w) i) (fun _ h => h.1)

theorem debits_fin (n k a : N M) (x : finite X) (y : finite Y') :
    finite (blocks (Level n) (debit n k a X Y')) :=
  section_fin (grid_fin (level_fin n) (pool_fin n k a x y))
    (fun i => (levelD (Num.const n) i.lo).and (debitD n k a x y i.lo i.hi))
    (fun _ h => ⟨h.1,h.2.1⟩)

theorem debit_total (n k a : N M) (x : finite X) (y : finite Y') :
    count (blocks (Level n) (debit n k a X Y')) ≤
      plus (area (count X) (count Y')) (count (workAt n k (coeff n X Y') a)) := by
  have b := grid_card (finite_card x) (finite_card y)
  have t := finite_card (workAt_fin n k a (coeff_in n x y))
  apply (finite_card (debits_fin n k a x y)).le (points_card b t)
    (f:=hi) (graph_exists (Num.norm (V.root M)).hi) (fun _ h => h.2.1)
  intro i j u v p
  have l := u.2.2
  rw [p] at l
  have d : lo i = lo j := by
    rcases l with ⟨l,t⟩|⟨l,t⟩ <;> rcases v.2.2 with ⟨r,e⟩|⟨r,e⟩
    · exact on_ext u.1 v.1 (fun b =>
        ⟨fun h => (t ⟨u.1,b,h⟩).elim,fun h => (e ⟨v.1,b,h⟩).elim⟩)
    · exact (nz (r.symm.trans l)).elim
    · exact (nz (l.symm.trans r)).elim
    exact t.symm.trans e
  exact (unpair _).symm.trans ((congr (congrArg cp d) p).trans (unpair _))

theorem debit_zero (x : finite X) (y : finite Y') (h : ¬tone n w) (k a : N M) :
    area (count X) (count Y') ≤ count (debit n k a X Y' w) := by
  apply (endpoint_card (grid_card (finite_card x) (finite_card y)) 0).subset
    (finite_card (debit_fin n k a w x y))
  exact fun _ t => ⟨.inl t,.inl ⟨t.1,h⟩⟩

theorem debit_nonzero (x : finite X) (y : finite Y') (h : tone n w) (u : tone n b)
    (g : Carries n a₀ w b) (r : a₀ < m) :
    area (coefficient n X w) (coefficient n Y' b) ≤ count (debit n m a₀ X Y' w) := by
  let e := cp w (cp b a₀)
  have z : links n m e := by
    simp only [links,relates,e,lo_cp,hi_cp]
    exact ⟨⟨h,u,g⟩,r⟩
  have t {p q : N M} (l : IU821FO.Card (grid (below p) (below q))
      (area (coefficient n X w) (coefficient n Y' b)))
      (a : coeff n X Y' (tag n e) = p) (d : coeff n X Y' (opposite n e) = q) :
      area (coefficient n X w) (coefficient n Y' b) ≤ count (debit n m a₀ X Y' w) := by
    let i := Num.norm (V.root M)
    apply l.le (finite_card (debit_fin n m a₀ w x y)) (f:=fun j => cp 1 (cp e j))
      (graph_exists ((Num.const _).cp ((Num.const _).cp i))) _
      (fun _ _ _ _ v => (cp_inj (cp_inj v).2).2)
    intro j c
    have s : work n m (coeff n X Y') (cp e j) := by
      simp only [work,Rect,lo_cp,hi_cp,Function.comp_apply,a,d]
      exact ⟨z,c⟩
    refine ⟨.inr ⟨lo_cp _ _,?_⟩,.inr ⟨lo_cp _ _,?_⟩⟩
    · rw [hi_cp]
      exact ⟨s,by simp only [e,lo_cp,hi_cp]⟩
    simp only [e,hi_cp,lo_cp]
  by_cases s : Takes n w a₀
  · apply t (area_card _ _)
    all_goals simp only [coeff,tag,opposite,e,lo_cp,hi_cp,s,ite_true,ite_eq_right nz]
  have v := area_card (coefficient n Y' b) (coefficient n X w)
  rw [area_swap] at v
  apply t v
  all_goals simp only [coeff,tag,opposite,e,lo_cp,hi_cp,s,ite_true,ite_false,ite_eq_right nz]

end IU223FO.Fixed
