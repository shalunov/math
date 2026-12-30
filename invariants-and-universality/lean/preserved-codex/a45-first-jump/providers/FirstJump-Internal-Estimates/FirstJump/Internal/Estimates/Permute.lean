import FirstJump.Internal.Estimates.Paid
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open RR.Internal RR.Internal.Listing RR.Internal.Reading
variable {f : Fn M} {P : N M → Prop} {U : Real M → Prop}
  {i j k l b n : N M} {I J : Γ → N M}


def remap (f : Fn M) (x : Real M) := tape (fun i => bit x (f i))
theorem remapD {X : Γ → Real M} (a : Inside f) (x : RV A X) :
    RV A (fun z => remap f (X z)) :=
  FnV.tape (bitD x.up ((FnV.fixed a).call (Num.norm (V.last A))))

theorem remap_bit (a : Inside f) (x : Real M) (i : N M) :
    bit (remap f x) i = bit x (f i) := by
  have h : Inside (fun i => bit x (f i)) :=
    graph_exists (bitD (RV.const x) ((FnV.fixed a).call (Num.norm (V.root M))))
  rw [remap,h.bit_tape,bit_bool]

def inverseAt (f : Fn M) (k j : N M) := pick 0 (fun i => i < k ∧ f i = j)
def footprint (f : Fn M) (k j : N M) := ∃ i, i < k ∧ f i = j

theorem invIn (a : Inside f) (k : N M) : Inside (inverseAt f k) := by
  let i := Num.norm (V.last (base M))
  exact graph_exists (Num.pick (r:=fun t j => j < k ∧ f j = asN M t)
    ((i.lt (Num.const _)).and (((FnV.fixed a).call i).eq (Num.norm (V.root M)).up)))

theorem footD (a : Inside f) (k : N M) : LocalPred M (footprint f k) := by
  intro Γ A I j
  let i := Num.norm (V.last A)
  exact D.exN ((i.lt (Num.const k)).and (((FnV.fixed a).call i).eq j.up))

theorem remap_count (a : Inside f) (v : ∀ i j, i < k → j < k → f i = f j → i = j)
    (h : ∀ i, i < k → f i < n) (d : Region M U) (u : Local k U) :
    size (fun x => U (remap f x)) n =
      times (size U k) (size (Lottery.Cell (footprint f k) (blank M)) n) := by
  let W := fun w x => Cyl (remap f x) k = w
  have z : (fun x => U (remap f x)) = meeting (slice U k) W := by
    funext x
    apply propext
    exact ⟨fun t => ⟨_,⟨_,rfl,t⟩,rfl⟩,fun ⟨w,t,r⟩ => from_slice u (by
      change Cyl _ _ = _ at r;rw [r];exact t)⟩
  rw [z]
  have g : ChoiceDef M W := fun i x => (cylD (remapD a x) (Num.const _)).eq i
  have t (w) : Local n (W w) := by
    intro x y e p
    have b : Agree (remap f x) (remap f y) k := by
      intro i l
      rw [remap_bit a,remap_bit a,e _ (h i l)]
    exact (cyl_eq b).symm.trans p
  apply meet_card g (size_card d k) (fun w _ => t w)
  · exact fun _ _ _ _ _ p q => p.symm.trans q
  rintro _ ⟨x,rfl,_⟩
  have p (i) (l : i < k) : inverseAt f k (f i) = i :=
    pick_spec ⟨l,rfl⟩ (fun j e => v j i e.1 l e.2)
  have e : W (Cyl x k) = Lottery.Cell (footprint f k) (remap (inverseAt f k) x) := by
    funext y
    apply propext
    constructor
    · intro z
      have w : Agree x (remap f y) k := agreeCyl (by
        change Cyl _ _ = _ at z; rw [←z];exact IU821FO.own _ _)
      rintro _ ⟨i,l,rfl⟩
      rw [remap_bit (invIn a k),p i l,w i l,remap_bit a]
    intro z
    apply cyl_eq
    intro i l
    have w := z _ ⟨i,l,rfl⟩
    rw [remap_bit (invIn a k),p i l] at w
    rw [remap_bit a,w]
  rw [e]
  exact Lottery.cell_eq (footD a k) _ _ n

theorem remap_price (a : Inside f) (v : ∀ i j, i < k → j < k → f i = f j → i = j)
    (d : Region M U) (u : Local k U) (p : Thin U b) :
    Thin (fun x => U (remap f x)) b := by
  obtain ⟨m,w⟩ := finite_bound a k
  have h (i) (l : i < k) := ltS.mpr (w i l)
  have t : Local (S m) (fun x => U (remap f x)) := by
    intro x y e
    apply u
    intro i l
    rw [remap_bit a,remap_bit a,e _ (h i l)]
  have r := remap_count a v h (univR M) (univL k)
  change size universeSet (S m) = _ at r
  rw [whole,whole] at r
  apply Reading.clopen_thin (P:=fun x => U (remap f x)) (fun x => d (remapD a x)) t
  rw [remap_count a v h d u,←times_shift,r]
  exact Grid.scaled_mono (clopen_price d u p) _

end FirstJump.Internal.Estimates
