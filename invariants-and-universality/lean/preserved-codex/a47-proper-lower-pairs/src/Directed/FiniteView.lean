import Directed.PredictionFiber
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
variable {T : N M → Real M → Real M}

/-- A model-indexed sequence of finite-prefix observations. The same
table at depth n approximates the whole family of labels. -/
def wrong (T : N M → Real M → Real M) (k n z : N M) (x : Real M) :=
  ¬ ∀ i, i < k → program (lo z) (hi z) i x = Cyl (T i x) n

def adequate (T : N M → Real M → Real M) (k n z : N M) :=
  Thin (wrong T k n z) (S n)

theorem wrongD (g : FamilyD M T) (k : N M) : Requests M (wrong T k) := by
  intro Γ A _ _ _ n z x
  apply IU823FO.D.neg
  apply IU823FO.D.allN
  let i := Num.norm (V.last A)
  exact (i.lt (Num.const k)).imp ((z.up.hi.look (i.cp (cylD x.up z.up.lo))).eq
    (cylD (g i x.up) n.up))

theorem adequateD (g : FamilyD M T) (k : N M) : SeqDef M (adequate T k) :=
  fun n z => coverD n.s (wrongD g k n.up.up z.up.up (RV.view (V.last _)))

theorem adequate_exists (ad : AD M) (g : FamilyD M T) (k n : N M) :
    ∃ z, adequate T k n z := by
  let L := fun i w x => w = Cyl (T i x) n
  have p : Requests M L := fun i w x => w.eq (cylD (g i x) (Num.const n))
  obtain ⟨U,m,Z,h,t⟩ := finite_table ad p (S n) k (fun _ _ _ => ⟨_,rfl⟩)
  refine ⟨cp m Z,h.sub ?_⟩
  intro x r
  apply Classical.byContradiction
  intro v
  exact r (fun i a => by rw [lo_cp,hi_cp]; exact t x v i a)

def book (T : N M → Real M → Real M) (k n : N M) := minim (adequate T k n)

theorem book_in (g : FamilyD M T) (k : N M) : Inside (book T k) := by
  apply graph_exists
  exact minD (P:=fun x => adequate T k (asN M x))
    (adequateD g k (Num.norm (V.root M)).up (Num.norm (V.last _)))

def viewAt (f : Fn M) (n i : N M) (x : Real M) :=
  program (lo (f n)) (hi (f n)) i x

theorem viewD (h : Inside f) {l : Γ → N M} (n : Num A p) (i : Num A l) (u : RV A x) :
    Num A (fun w => viewAt f (p w) (l w) (x w)) :=
  let t := (FnV.fixed h).call n
  t.hi.look (i.cp (cylD u t.lo))

theorem view_agree (h : Agree X Y (lo (f n))) (i : N M) :
    viewAt f n i X = viewAt f n i Y := by
  rw [viewAt,viewAt,program,program,cyl_eq h]

def Fits (f : Fn M) (k : N M) (T : N M → Real M → Real M) :=
  ∀ n, Thin (fun x => ¬∀ i, i < k → viewAt f n i x = Cyl (T i x) n) (S n)

theorem fits_book (ad : AD M) (g : FamilyD M T) (k : N M) : Fits (book T k) k T :=
  fun n => (min_spec (SeqDef.row (adequateD g k) n) (adequate_exists ad g k n)).1

theorem fits_eventually (ad : AD M) (g : FamilyD M T) (h : Inside f) (v : Fits f k T) :
    AE (fun x => ∃ b, ∀ n, b ≤ n → ∀ i, i < k → viewAt f n i x = Cyl (T i x) n) := by
  intro b
  let L := fun j x => wrong T k (plus b j) (f (plus b j)) x
  have l : ChoiceDef M L :=
    fun i x => wrongD g k ((Num.const b).add i) ((FnV.fixed h).call ((Num.const b).add i)) x
  have t (j) : Thin (L j) (plus b (S j)) := by
    rw [ps];exact v _
  apply (thin_sum ad l t).sub
  intro x p
  apply Classical.byContradiction
  intro u
  apply p
  refine ⟨b,fun n a => ?_⟩
  obtain ⟨j,rfl⟩ := apart a
  exact not_not.mp fun q => u ⟨j,q⟩

end Predictor

end Directed
