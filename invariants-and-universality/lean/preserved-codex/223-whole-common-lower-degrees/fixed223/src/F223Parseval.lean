import F223Exchange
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

theorem level_fin (n : N M) : finite (Level n) :=
  ⟨fun i => levelD (Num.const _) i,(level_count n).bounded⟩

theorem diag_card (h : IU821FO.Card X m) :
    IU821FO.Card (fun i => grid X X i ∧ lo i = hi i) m := by
  let i := Num.norm (V.root M)
  apply h.map (f:=fun j => cp j j) (graph_exists (i.cp i)) (fun _ _ _ _ e => (cp_inj e).1)
  intro j
  constructor
  · exact fun t => ⟨_,t.1.1,by rw [←unpair j]; simp only [lo_cp]; rw [t.2]⟩
  rintro ⟨i,u,rfl⟩
  simp only [grid,blocks,lo_cp,hi_cp,u,and_self]

def gram (n w i : N M) := Polarity n (unword (lo i)) (unword (hi i)) w

theorem gramD (n : N M) : SeqDef M (gram n) :=
  fun w i => polarityD n w (unwordD i.lo) (unwordD i.hi)

theorem orthogonal_diag (x : ∀ i, X i → Level n i) (h : grid X X i₀) :
    marked (Level n) (reverse (gram n) i₀) True =
      plus (marked (Level n) (reverse (gram n) i₀) False)
        (if lo i₀ = hi i₀ then pow n else 0) := by
  have r : Agree (unword (lo i₀)) (unword (hi i₀)) n ↔ lo i₀ = hi i₀ :=
    ⟨lev_agree (x _ h.1) (x _ h.2),fun e _ _ => by rw [e]⟩
  have u := orthogonal n (unword (lo i₀)) (unword (hi i₀))
  rw [r] at u
  exact u

theorem gram_square (d : finite X) (n w : N M) :
    marked (grid X X) (gram n w) True =
      plus (marked (grid X X) (gram n w) False)
        (area (coefficient n X w) (coefficient n X w)) :=
  match_square (A:=fun i => sign n w (unword i)) d (fun i => signD n (Num.const _) (unwordD i))

theorem parseval (ad : AD M) (d : finite X) (x : ∀ i, X i → Level n i) :
    count (Rect (Level n) (coefficient n X) (coefficient n X)) = stretch (count X) n := by
  have b := coefficient_in n d.1
  have y := grid_fin d d
  have z : LocalPred M (fun i => lo i = hi i) := fun i => i.lo.eq i.hi
  have t : SeqDef M (markedLevel n (fun i => lo i = hi i)) :=
    fun i j => (z i).and (levelD (Num.const _) j)
  have a := marked_blocks z n (diag_card (finite_card d)) y.1
  have e : IU821FO.Card (blocks (Level n) (box (coefficient n X) (coefficient n X)))
      (count (Rect (Level n) (coefficient n X) (coefficient n X))) :=
    rect_card (level_fin n).1 (level_fin n).2 b b
  apply anti
  · apply exchange ad (level_fin n) y (gramD n) (boxD b b) t e a
    · exact fun i _ => ⟨_,area_card _ _,.inl (gram_square d n i).symm⟩
    exact fun i h => ⟨_,markedLevel_card _ _,.inl (orthogonal_diag x h)⟩
  apply exchange (A₁:=reverse (gram n)) ad y (level_fin n)
    (fun i j => gramD n j i) t (boxD b b) a e
  · exact fun i h => ⟨_,markedLevel_card _ _,.inl (orthogonal_diag x h).symm⟩
  exact fun i _ => ⟨_,area_card _ _,.inl (gram_square d n i)⟩

end IU223FO.Fixed
