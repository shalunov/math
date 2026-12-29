import RR.ModelCube
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery

variable {w l r : N M}

def slide (n z : N M) := edit (S n) (hi z) n (lo z)
theorem slide_in (n : N M) : Inside (slide n) :=
  graph_exists (editD (Num.const _) (Num.norm (V.root M)).hi
    (Num.const _) (Num.norm (V.root M)).lo)

theorem slide_get (r l n : N M) :
    look (slide n (cp l r)) n = l := by
  rw [slide,edit_get (next _),ite_eq_left rfl,lo_cp]

theorem slide_old (r l : N M) (h : i < n) :
    look (slide n (cp l r)) i = look r i := by
  rw [slide,edit_get (trans h (next _)),ite_eq_right (ne_of_lt h),hi_cp]

theorem slide_box (h : Box n w r) (t : l < w) : Box (S n) w (slide n (cp l r)) := by
  unfold slide edit
  apply box_tab (edit_in _ _ _)
  intro j v
  rw [lo_cp,hi_cp]
  split
  · exact t
  rename_i q
  exact h.2 _ ((ltS.mp v).resolve_left q)

theorem slide_img (n w z : N M) :
    Box (S n) w z ↔ ∃ y, pile w (fun _ => Box n w) y ∧ slide n y = z := by
  constructor
  · intro h
    let r := tab n (look z)
    have t := h.2 n (next _)
    have u : Box n w r := box_tab (look_in z) (fun _ a => h.2 _ (trans a (next _)))
    refine ⟨cp (look z n) r,(pile_iff ..).mpr ⟨t,u⟩,(slide_box u t).eq h ?_⟩
    intro j v
    rcases ltS.mp v with rfl|e
    · rw [slide_get]
    rw [slide_old _ _ e,look_tab (look_in _) e]
  rintro ⟨_,⟨i,y,t,p,rfl⟩,rfl⟩
  exact slide_box p t

def volume (w n : N M) := iter 1 (fun _ z => times w z) n
theorem vol_step (w : N M) : Step (fun _ z => times w z) :=
  fun _ y => timesD (Num.const _) y
theorem volumeD {W H : Γ → N M} (u : Num A W) (v : Num A H) :
    Num A (fun t => volume (W t) (H t)) :=
  Num.iter (s:=fun t _ z => times (W t) z) (Num.const _) v
    (timesD u.up.up (Num.norm (V.last _)))

theorem box_card (w n : N M) : Card (Box n w) (volume w n) := by
  apply D.ind (r:=fun j => Card (Box j w) (volume w j)) _ _ _ n
  · let i := Num.norm (V.root M)
    exact cardD (P:=fun z => Box (asN M z) w)
      (boxD i.up (Num.const _) (Num.norm (V.last _))) (volumeD (Num.const _) i)
  · rw [volume,iter_zero _ (vol_step w)]
    have b : Box 0 w (tab 0 (fun _ => w)) := box_tab (inside_const _) (fun i h => (lt0 i h).elim)
    exact Card.one fun x => ⟨fun h => h.eq b (fun i v => (lt0 i v).elim),by rintro rfl; exact b⟩
  intro k h
  rw [volume,iter_succ _ (vol_step w)]
  apply (copies_card (fun z => boxD (Num.const _) (Num.const _) z) h w).map
    (slide_in k) _ (slide_img k w)
  rintro _ _ ⟨i,y,_,a,rfl⟩ ⟨j,z,_,b,rfl⟩ e
  have c (t) := congrArg (fun u => IU823FO.look u t) e
  have q := c k
  rw [slide_get,slide_get] at q
  rw [q,a.eq b (fun t l => by simpa only [slide_old _ _ l] using c t)]

end Lottery

end Listing
end RR.Internal
