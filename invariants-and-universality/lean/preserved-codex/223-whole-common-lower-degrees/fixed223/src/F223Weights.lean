import F223Charge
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

def tone (n i : N M) := Level n i ∧ ∃ k, On n i k
def modes (n : N M) := points (tone n) (tone n)
def links (n k i : N M) := relates n (tone n) (tone n) i ∧ hi (hi i) < k

theorem toneD (n : N M) : LocalPred M (tone n) :=
  fun i => (levelD (Num.const _) i).and (D.exN (onD n i.up (Num.norm (V.last _))))

theorem modesD (n : N M) : LocalPred M (modes n) :=
  fun i => ((i.lo.eq (Num.const _)).and (toneD n i.hi)).or
    ((i.lo.eq (Num.const _)).and (toneD n i.hi))

theorem modes_finite (n : N M) : Bounded (modes n) := by
  have c := finite_level (toneD n) (n:=n) (fun i h => h.1)
  exact ((endpoint_card c 0).add (endpoint_card c 1) (T:=modes n)
    (fun _ a b => nz (b.1.symm.trans a.1)) (fun _ => Iff.rfl)).bounded

theorem linksD (n k : N M) : LocalPred M (links n k) := by
  intro Γ A i a
  apply D.and _ (a.hi.hi.lt (Num.const k))
  apply D.and (toneD n a.lo)
  apply D.and (toneD n a.hi.lo)
  apply D.allN
  let j := Num.norm (V.last A)
  have z := ((FnV.fixed (rows_computable (fun _ : N M => 0)).1.1).call j.lo).cp
    (walkD a.hi.hi.up j.hi)
  exact (onD n a.lo.up j).iff (onD n a.hi.lo.up z)

theorem links_finite (n k : N M) : Bounded (links n k) := by
  obtain ⟨t,b⟩ := (level_count n).bounded
  refine ⟨cp t (cp t k),fun i h => ?_⟩
  have z := bound_cp (b _ h.1.1.1) (bound_cp (b _ h.1.2.1.1) h.2)
  rwa [unpair,unpair] at z

def energy (n : N M) (f : Fn M) := count (Rect (modes n) f f)
def products (n k : N M) (f : Fn M) :=
  count (Rect (links n k) (f ∘ tag n) (f ∘ opposite n))

/-- For all internal levels, and all internal natural-valued weights
on tagged nonempty frequencies, the sum of edge products over the
first 4^l colors is at most 2^l times the sum of all squared weights. -/
theorem weighted_incidence (ad : AD M) (n l : N M) (v : Inside f) :
    products n (pow (plus l l)) f ≤ stretch (energy n f) l := by
  let k := pow (plus l l)
  have d : LocalPred M (links n k) := linksD n k
  have h := links_finite n k
  have a := IU821FO.compose v (tag_inside n)
  have b := IU821FO.compose v (opposite_inside n)
  have m := rect_card (modesD n) (modes_finite n) v v
  have z := rect_card d h a b
  have x := rect_card d h a a
  have y := rect_card d h b b
  have p : frequency n (tone n) := fun _ => id
  have r := square_spread (modesD n) v (tag_inside n) (inside_const 0) m x
    (fun i t => (endpoint_pair t.1).1) (l:=0) (fun _ _ => pow_pos _)
    (fun _ _ u w t _ => tag_injective p p u.1 w.1 t)
  rw [stretch_zero] at r
  have t := square_spread (modesD n) v (opposite_inside n)
    (q:=fun i => hi (hi i)) (graph_exists (Num.norm (V.root M)).hi.hi) m y
    (fun i t => (endpoint_pair t.1).2) (l:=plus l l) (fun _ g => g.2)
    (fun _ _ u w => opposite_injective p p u.1 w.1)
  have c := two_rectangles (rect_widen ad d h a b z l) (square_widen ad d h a x l) y
  have w := doubled_le (ll c (sum_mono (stretch_mono _ r) t))
  rw [stretch_assoc] at w
  exact cancel_stretch w

def three (M : Model.{u}) : N M := S (S 1)

theorem sixty_four (ad : AD M) (n : N M) (v : Inside f) :
    products n (colors (three M)) f ≤ stretch (energy n f) (three M) := by
  have h : colors (three M) = pow (plus (three M) (three M)) := by
    unfold colors
    rw [show plus (three M) (three M) = S (S (S (three M))) by
      unfold three; rw [ps,ps,show (1:N M) = S 0 from rfl,ps,p0]]
    rw [pow,pow,stretch_s 1 (S (S (three M)))]
    rfl
  rw [h]
  exact weighted_incidence ad _ _ v

end IU223FO.Fixed
