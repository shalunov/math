import MartinLR.Transfer.Window

/-! A single stream of tape signs occupies the increasing positions
k (S (cp j b)). Everything else can be frozen while it is varied. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

namespace SignStream
variable {k : Fn M} {i j n t m : N M} {x y s : Real M}
  {I : Γ → N M} {X Y : Γ → Real M}

def address (k : Fn M) (j b : N M) := k (S (cp j b))
def frozen (k : Fn M) (j i : N M) := ¬∃ b, address k j b = i
def tapped (k : Fn M) (j n i : N M) := ∃ b, b < n ∧ address k j b = i
def origin (k : Fn M) (j i : N M) := pick 0 (fun b => address k j b = i)

def Increasing (k : Fn M) := ∀ i j, i<j → k i < k j
theorem inject (h : Increasing k) (e : k i = k j) : i=j := by
  rcases total i j with (v|v)|v
  · exact v
  · exact (ne_of_lt (h _ _ v) e).elim
  exact (ne_of_lt (h _ _ v) e.symm).elim

theorem inc (h : Increasing k) (j : N M) : Increasing (address k j) :=
  fun _ _ l => h _ _ (ltS.mpr (Sle.mpr (cp_lt (strictR _ l))))

theorem large (u : Inside k) (h : Increasing k) (n : N M) : n ≤ k n := by
  apply D.ind (r:=fun i => i ≤ k i) _ (zle _) _ n
  · let i := Num.norm (V.root M)
    exact i.le ((FnV.fixed u).call i)
  exact fun i p => Sle.mpr (llt p (h _ _ (next i)))

theorem addressD (u : Inside k) (j) (i : Num A I) :
    Num A (fun z => address k j (I z)) :=
  (FnV.fixed u).call ((Num.const _).cp i).s
theorem frozenD (u : Inside k) (j) : LocalPred M (frozen k j) := by
  intro Γ A I i
  apply D.neg
  apply D.exN
  exact (addressD u j (Num.norm (V.last A))).eq i.up
theorem tappedD (u : Inside k) (j n) : LocalPred M (tapped k j n) := by
  intro Γ A I i
  apply D.exN
  let b := Num.norm (V.last A)
  exact (b.lt (Num.const _)).and ((addressD u _ b).eq i.up)
theorem originD (u : Inside k) (j) (i : Num A I) :
    Num A (fun z => origin k j (I z)) := by
  apply Num.pick
  exact (addressD u _ (Num.norm (V.last _))).eq i.up

def overwrite (k : Fn M) (j : N M) (x s : Real M) :=
  tape (fun i => if frozen k j i then bit x i else bit s (origin k j i))

theorem overwriteD (u : Inside k) (j) (x : RV A X) (s : RV A Y) :
    RV A (fun z => overwrite k j (X z) (Y z)) := by
  let i := Num.norm (V.last A)
  exact FnV.tape (Num.cond (frozenD u j i) (bitD x.up i) (bitD s.up (originD u j i)))

theorem write_bit (u : Inside k) (j) (x s : Real M) (b) :
    bit (overwrite k j x s) b =
    if frozen k j b then bit x b else bit s (origin k j b) := by
  let i := Num.norm (V.root M)
  have a : Inside (fun b => if frozen k j b then bit x b else bit s (origin k j b)) :=
    graph_exists (Num.cond (frozenD u j i) (bitD (RV.const _) i)
      (bitD (RV.const _) (originD u _ i)))
  rw [overwrite,a.bit_tape]
  split <;> exact bit_bool _ _

theorem origin_eq (h : Increasing k) (j b) : origin k j (address k j b) = b :=
  pick_spec (p:=fun t => address k j t = address k j b) rfl
    (fun _ e => inject (inc h j) e)

theorem at_bit (u : Inside k) (h : Increasing k) (j) (x s : Real M) (b) :
    bit (overwrite k j x s) (address k j b) = bit s b := by
  have n : ¬frozen k j (address k j b) := fun e => e ⟨b,rfl⟩
  rw [write_bit u,ite_eq_right n,origin_eq h]

theorem stream (u : Inside k) (h : Increasing k) (j) (x s : Real M) :
    Affine.stream k (overwrite k j x s) j = s := by
  apply Real.by_bit
  intro b
  rw [Affine.stream_bit u]
  exact at_bit u h _ _ _ _

theorem different (u : Inside k) (h : Increasing k) (v : i≠j) (x s : Real M) :
    Affine.stream k (overwrite k j x s) i = Affine.stream k x i := by
  apply Real.by_bit
  intro b
  have e : frozen k j (k (S (cp i b))) := by
    rintro ⟨t,p⟩
    exact v (cp_inj (injS (inject h p))).1.symm
  rw [Affine.stream_bit u,Affine.stream_bit u,write_bit u,ite_eq_left e]

theorem before_slot (u : Inside k) (h : Increasing k) (x : Real M) (j)
    (e : Agree s y n) : Agree (overwrite k j x s) (overwrite k j x y) (k n) := by
  intro i l
  rw [write_bit u,write_bit u]
  by_cases p : frozen k j i
  · rw [ite_eq_left p,ite_eq_left p]
  obtain ⟨b,rfl⟩ := not_not.mp p
  have a : S (cp j b)<n := (total _ _).resolve_left fun w =>
    nlt (w.elim (fun g => Or.inl (congrArg k g)) (fun g => le_of_lt (h _ _ g))) l
  rw [ite_eq_right p,ite_eq_right p,origin_eq h]
  exact e _ (llt (ll (cpR _ _) (le_of_lt (next _))) a)

theorem write_local (u : Inside k) (h : Increasing k) (x : Real M) (j)
    (e : Agree s y n) : Agree (overwrite k j x s) (overwrite k j x y) n :=
  (before_slot u h x j e).mono (large u h n)

theorem fill_eq (u : Inside k) (h : Increasing k) (x y : Real M) (j) :
    overwrite k j x (Affine.stream k y j) = fill (frozen k j) x y := by
  apply Real.by_bit
  intro i
  rw [write_bit u,fill_bit (frozenD u _)]
  by_cases p : frozen k j i
  · rw [ite_eq_left p,ite_eq_left p]
  obtain ⟨b,rfl⟩ := not_not.mp p
  rw [ite_eq_right p,ite_eq_right p,origin_eq h,Affine.stream_bit u]
  rfl

def Event (k : Fn M) (j n w : N M) (y : Real M) := Cyl (Affine.stream k y j) n = w
def factor (k : Fn M) (j n m : N M) := size (Cell (tapped k j n) (blank M)) m

theorem streamD (u : Inside k) {Y : Γ → Real M} (j) (y : RV A Y) :
    RV A (fun z => Affine.stream k (Y z) j) :=
  FnV.tape (bitD y.up (addressD u j (Num.norm (V.last _))))

theorem row_agree (u : Inside k) (h : Increasing k) (l : address k j n ≤ m) (e : Agree x y m) :
    Agree (Affine.stream k x j) (Affine.stream k y j) n := by
  intro b t
  rw [Affine.stream_bit u,Affine.stream_bit u]
  exact e _ (tll (inc h _ _ _ t) l)

theorem event_cell (u : Inside k) (h : Increasing k) (j n) (x : Real M) :
    Event k j n (Cyl x n) = Cell (tapped k j n) (overwrite k j x x) := by
  funext y
  apply propext
  constructor
  · rintro e _ ⟨b,l,rfl⟩
    rw [at_bit u h]
    have a : Agree x (Affine.stream k y j) n :=
      agreeCyl (by rw [←show Cyl (Affine.stream k y j) n=Cyl x n from e];exact own _ _)
    have f := a _ l
    rw [Affine.stream_bit u] at f
    exact f
  intro g
  apply cyl_eq
  intro b l
  have e := g _ ⟨b,l,rfl⟩
  rw [at_bit u h] at e
  rw [Affine.stream_bit u]
  exact e.symm

theorem count {P : Real M → Prop} (u : Inside k) (h : Increasing k) (l : address k j n ≤ m)
    (p : Region M P) (a : Local n P) :
    size (fun x => P (Affine.stream k x j)) m = times (size P n) (factor k j n m) := by
  have e : (fun x => P (Affine.stream k x j)) = meeting (slice P n) (Event k j n) := by
    funext x
    exact propext ⟨fun t => ⟨_,⟨_,rfl,t⟩,rfl⟩,
      fun ⟨w,t,b⟩ => from_slice a (by rw [show Cyl (Affine.stream k x j) n = w from b];exact t)⟩
  rw [e]
  apply meet_card (fun i x => (cylD (streamD u _ x) (Num.const _)).eq i) (size_card p n)
  · exact fun _ _ _ _ e f => (cyl_eq (row_agree u h l e)).symm.trans f
  · exact fun _ _ _ _ _ e f => Eq.trans (Eq.symm e) f
  rintro _ ⟨x,rfl,_⟩
  rw [event_cell u h]
  exact cell_eq (tappedD u j n) _ _ _

theorem price {P : Real M → Prop} (u : Inside k) (h : Increasing k) (j)
    (p : Region M P) (a : Local n P) (v : Thin P t) :
    Thin (fun y => P (Affine.stream k y j)) t := by
  let m := address k j n
  have l : address k j n ≤ m := refl _
  have w := count u h l (RR.Internal.Reading.univR M) (RR.Internal.Reading.univL n)
  change size RR.Internal.Reading.universeSet m = _ at w
  rw [whole,whole] at w
  apply RR.Internal.Reading.clopen_thin (P:=fun y => P (Affine.stream k y j))
    (fun y => p (streamD u _ y)) (fun _ _ e => a _ _ (row_agree u h l e))
  rw [count u h l p a,←times_shift,w]
  exact Grid.scaled_mono (clopen_price p a v) _

end SignStream
end MartinLR.Transfer
