import F223Debit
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

def hitAt (n : N M) (R P : Real M → Prop) (a i : N M) :=
  slice R n i ∧ P (motion a (unword i))
def projectAt (n a i : N M) := Agree (unword (lo i)) (motion a (unword (hi i))) n
def testAt (n a i w : N M) := Polarity n (unword (lo i)) (motion a (unword (hi i))) w

theorem cube_fin (p : Region M P) (n : N M) : finite (slice P n) :=
  ⟨slice_local p n,(size_card p n).bounded⟩

theorem hitAtD (n : N M) (r : Region M R) (p : Region M P) : SeqDef M (hitAt n R P) :=
  fun a i => (slice_local r n i).and (p (signals M a (unwordD i)))

theorem hitAt_card (n a : N M) (r : Region M R) (p : Region M P) :
    IU821FO.Card (hitAt n R P a) (count (hitAt n R P a)) :=
  finite_card (section_fin (cube_fin r n) (fun i => hitAtD n r p (Num.const a) i)
    (fun _ h => h.1))

theorem hit_project (a : N M) (r : Region M R) (p : Region M P) (d : Local n P) :
    IU821FO.Card (fun i => grid (slice P n) (slice R n) i ∧ projectAt n a i)
      (count (hitAt n R P a)) := by
  let f := fun i => cp (Cyl (motion a (unword i)) n) i
  have v : Inside f := by
    let i := Num.norm (V.root M)
    exact graph_exists ((cylD (signals M (Num.const a) (unwordD i)) (Num.const _)).cp i)
  apply (hitAt_card n a r p).map v (fun _ _ _ _ e => (cp_inj e).2)
  intro i
  constructor
  · rintro ⟨⟨x,y⟩,t⟩
    have l := (lev_round (hitLevel x)).trans (cyl_eq t)
    exact ⟨hi i,⟨y,d _ _ t (at_word x d)⟩,by unfold f; rw [←l,unpair]⟩
  rintro ⟨j,h,rfl⟩
  simp only [f,grid,blocks,projectAt,lo_cp,hi_cp]
  exact ⟨⟨⟨_,rfl,h.2⟩,h.1⟩,rev (agreeCyl (unword_cyl _))⟩

theorem testAt_bound (r : Region M R) (p : Region M P) (d : Local n P)
    (z : Local n (fun y => P (motion a₀ y))) (v : a₀ < m) (_h : Level n w) :
    let X := slice P n
    let Y := slice R n
    marked (grid X Y) (reverse (testAt n a₀) w) True ≤
      plus (marked (grid X Y) (reverse (testAt n a₀) w) False)
        (count (debit n m a₀ X Y w)) := by
  let x := cube_fin p n
  let y := cube_fin r n
  dsimp only
  by_cases t : tone n w
  · by_cases u : ∃ b, tone n b ∧ Carries n a₀ w b
    · obtain ⟨b,s,j⟩ := u
      have e : reverse (testAt n a₀) w = matchAt
          (fun i => sign n w (unword i)) (fun i => sign n b (unword i)) := by
        funext i
        simp only [reverse,testAt,Polarity,matchAt,sign_push j]
      rw [e]
      exact ll (match_bound x y (fun i => signD n (Num.const _) (unwordD i))
        (fun i => signD n (Num.const _) (unwordD i)))
        (monoR _ (debit_nonzero x y t s j v))
    have q := unsupported_balanced p d z t u
    have a := match_balanced (A:=fun i => sign n w (unword i))
      (B:=fun i => sign n w (motion a₀ (unword i))) x y
      (fun i => signD n (Num.const _) (unwordD i))
      (fun i => signD n (Num.const _) (signals M (Num.const _) (unwordD i))) q
    exact ll (.inl a) (leP _ _)
  have b := grid_fin x y
  have a : LocalPred M (reverse (testAt n a₀) w) := fun i =>
    polarityD n (Num.const _) (unwordD i.lo) (signals M (Num.const _) (unwordD i.hi))
  have u := (side_card b.1 b.2 a True).subset (grid_card (finite_card x) (finite_card y))
    (fun _ j => j.1)
  exact ll (ll u (debit_zero x y t _ _)) (leQ _ _)

theorem correlation (ad : AD M) (r : Region M R) (p : Region M P) (d : Local n P)
    (z : Local n (fun y => P (motion a₀ y))) (v : a₀ < m) :
    stretch (count (hitAt n R P a₀)) n ≤ plus (area (size P n) (size R n))
      (count (workAt n m (coeff n (slice P n) (slice R n)) a₀)) := by
  have x := cube_fin p n
  have y := cube_fin r n
  have e := grid_fin x y
  have u : SeqDef M (testAt n a₀) := fun i j =>
    polarityD n j (unwordD i.lo) (signals M (Num.const _) (unwordD i.hi))
  have t : LocalPred M (projectAt n a₀) := fun i =>
    agreeD (unwordD i.lo) (signals M (Num.const _) (unwordD i.hi)) (Num.const _)
  have b : SeqDef M (markedLevel n (projectAt n a₀)) :=
    fun i j => (t i).and (levelD (Num.const _) j)
  apply ll _ (debit_total n m a₀ x y)
  apply exchange ad e (level_fin n) u b (debitD n m a₀ x y)
    (marked_blocks t n (hit_project a₀ r p d) e.1)
    (finite_card (debits_fin n m a₀ x y))
  · exact fun i _ => ⟨_,markedLevel_card _ _,.inl (orthogonal n (unword (lo i))
      (motion a₀ (unword (hi i)))).symm⟩
  exact fun w h => ⟨_,finite_card (debit_fin n m a₀ w x y),testAt_bound r p d z v h⟩

end IU223FO.Fixed
