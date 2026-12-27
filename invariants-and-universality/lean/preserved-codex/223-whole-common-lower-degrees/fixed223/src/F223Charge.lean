import F223Scale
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

def points (X Y : N M → Prop) (i : N M) := endpoint X 0 i ∨ endpoint Y 1 i
def opposite (n j : N M) :=
  if Takes n (lo j) (hi (hi j)) then cp 1 (lo (hi j)) else cp 0 (lo j)

theorem opposite_inside (n : N M) : Inside (opposite n) := by
  let k := Num.norm (V.root M)
  exact graph_exists (Num.cond (takesD n k.lo k.hi.hi)
    ((Num.const _).cp k.hi.lo) ((Num.const _).cp k.lo))

theorem endpoint_pair (h : relates n X Y' i') :
    points X Y' (tag n i') ∧ points X Y' (opposite n i') := by
  have a : points X Y' (cp 0 (lo i')) :=
    .inl ⟨lo_cp _ _,by rw [hi_cp]; exact h.1⟩
  have b : points X Y' (cp 1 (lo (hi i'))) :=
    .inr ⟨lo_cp _ _,by rw [hi_cp]; exact h.2.1⟩
  unfold tag opposite
  split
  · exact ⟨a,b⟩
  exact ⟨b,a⟩

theorem opposite_injective (a : frequency n X) (b : frequency n Y')
    (u : relates n X Y' i') (v : relates n X Y' j') (z : opposite n i' = opposite n j')
    (k : hi (hi i') = hi (hi j')) : i' = j' := by
  unfold opposite at z
  split at z <;> split at z
  · have e := (cp_inj z).2
    have f := u.2.2
    rw [k,e] at f
    exact pack_eq (carries_injective (a _ u.1).1 (a _ v.1).1 f v.2.2) e k
  · exact (nz (cp_inj z).1).elim
  · exact (nz (cp_inj z).1.symm).elim
  have e := (cp_inj z).2
  have f := u.2.2
  rw [k,e] at f
  exact pack_eq e (carries_unique (b _ u.2.1).1 (b _ v.2.1).1 f v.2.2) k

/-- Pulling back a square along an internally coded map with a
2^l-valued separating label costs at most a factor of 2^l. -/
theorem square_spread (h : LocalPred M X) (v : Inside f)
    (u : Inside p) (r : Inside q)
    (a : IU821FO.Card (Rect X f f) m)
    (b : IU821FO.Card (Rect E' (f ∘ p) (f ∘ p)) n)
    (e : ∀ i, E' i → X (p i)) (k : ∀ i, E' i → q i < pow l)
    (inj : ∀ i j, E' i → E' j → p i = p j → q i = q j → i = j) :
    n ≤ stretch m l := by
  obtain ⟨B,j,y⟩ := (embeds_iff (range_card (pow l)) (level_count l)).mpr (refl _)
  let map := fun i => cp (cp (p (lo i)) (hi i)) (val M B (q (lo i)))
  have d : Inside map := by
    let i := Num.norm (V.root M)
    exact graph_exists ((((FnV.fixed u).call i.lo).cp i.hi).cp
      ((FnV.fixed (fnVal M B)).call ((FnV.fixed r).call i.lo)))
  apply b.le (copy_count (rectD h v v) a l) d
  · intro i w
    refine ⟨_,_,rfl,?_,j _ (k _ w.1)⟩
    simp only [Rect,lo_cp,hi_cp]
    exact ⟨e _ w.1,w.2⟩
  intro i t x z g
  obtain ⟨u,w⟩ := cp_inj g
  obtain ⟨s,t'⟩ := cp_inj u
  have l := inj _ _ x.1 z.1 s (y _ _ (k _ x.1) (k _ z.1) w)
  exact (unpair _).symm.trans ((congr (congrArg cp l) t').trans (unpair _))

theorem doubled_le {a b : N M} (h : plus a a ≤ plus b b) : a ≤ b := by
  apply cancel_stretch (n:=(1:N M))
  rwa [show (1:N M) = S 0 from rfl,stretch_s,stretch_s,stretch_zero,stretch_zero]

end IU223FO.Fixed
