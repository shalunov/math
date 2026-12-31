import Edge.Section
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {F H : Real M → Prop}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

open CohenInternal
variable {s₀ : N M} {α : Fn M}

/-- A finite prefix probability bound supplied by a uniform digit sampler.
At precision α n the probability of any specified prefix is at most 4⁻ⁿ. -/
def diffuse (s₀ : N M) (α : Fn M) :=
  ∀ n t Y, stretch (size (fun V => writes s₀ V t (α n) Y) t) (plus n n) ≤ pow t

def overweight (e : N M) (P : Real M) (α : Fn M) (n t : N M) (Y : Real M) :=
  pow t < stretch (size (trial e P Y (α n) t) t) n

theorem over_move (p : Agree X Y (α n)) (h : overweight e P α n t X) :
    overweight e P α n t Y :=
  tll h (stretch_mono _ (size_mono (trialR _ _ _ _ _) (trialR _ _ _ _ _) t
    fun _ v => writes.change v p))

theorem over_grow (l : t ≤ m) (h : overweight e P α n t X) : overweight e P α n m X := by
  obtain ⟨j,rfl⟩ := apart l
  have r := stretch_lt j h
  unfold pow at r
  rw [←stretch_assoc,stretch_swap,←size_scale (trialR _ _ _ _ _) (trialL _ _ _ _ _)] at r
  exact tll r (stretch_mono _ (size_mono (trialR _ _ _ _ _) (trialR _ _ _ _ _) _
    fun _ v => writes.grow v (leP _ _)))

def flagged (e s₀ : N M) (P : Real M) (α : Fn M) (n t : N M) (V : Real M) :=
  ∃ w, w < t ∧ writes s₀ V t (α n) (sample w) ∧ overweight e P α n t (sample w)

theorem flagged_stages (e s₀ : N M) (u : Computes (bit P) α) : Stages P (flagged e s₀ P α) := by
  constructor
  · rintro _ _ _ _ h ⟨w,q,b,c⟩
    exact ⟨w,q,b.localize h,c⟩
  · rintro _ _ _ h _ ⟨w,q,b,c⟩
    exact ⟨w,tll q h,b.grow h,over_grow h c⟩
  unfold flagged
  apply checkSome _ ident.right.left
  exact (writesPC s₀ (Digits.word ident.left.right.right) ident.left.right.left
    (u.ap ident.left.left) (Digits.word ident.right)).both
      (Check.lt (shiftPC (kon 1) ident.left.right.left) (shiftPC
        (trialCount e (Digits.fixed (TLe.refl _)) (Digits.word ident.right)
          (u.ap ident.left.left) ident.left.right.left) ident.left.left))

theorem writeD (e : N M) (a : RV A x) (b : Num A p) (c : Num A q) (r : RV A y) :
    D A (fun z => writes e (x z) (p z) (q z) (y z)) := by
  apply D.allN
  let i := Num.norm (IU823FO.V.last A)
  apply D.imp (i.lt c.up)
  apply D.exN
  let t := Num.norm (IU823FO.V.last A.up)
  exact (t.lt b.up.up).and ((validD a.up.up t).and
    (rowD t (Num.const _) i.up (bitD r.up.up i.up)))

def piece (s₀ t : N M) (F : Real M → Prop) (i : N M) (Y V : Real M) :=
  F V ∧ writes s₀ V t i Y

theorem pieceR (s₀ t : N M) (d : Region M F) (i : N M) (Y : Real M) : Region M (piece s₀ t F i Y) :=
  fun v => (d v).and (writeD _ v (Num.const _) (Num.const _) (RV.const _))

theorem pieceSizeD (s₀ t : N M) (d : Region M F) (i : Num A p) (b : RV A y) :
    Num A (fun z => size (piece s₀ t F (p z) (y z)) t) := by
  apply countD (P:=fun z => slice (piece s₀ t F (p z) (y z)) t)
  apply D.exR
  let v := RV.view (IU823FO.V.last A.up)
  exact ((Num.norm (IU823FO.V.last A)).up.eq (cylD v (Num.const _))).and
    ((d v).and (writeD _ v (Num.const _) i.up.up b.up.up))

theorem piece_split (d : Region M F) (l : Local t F)
    (h : ∀ V, F V → ∃ W, writes s₀ V t m W) (u : i < m)
    (a : Agree B X i) (b : Agree B Y i) (g : bit X i = 0) (f : bit Y i = 1) :
    size (piece s₀ t F i B) t =
      plus (size (piece s₀ t F (S i) X) t) (size (piece s₀ t F (S i) Y) t) := by
  apply size_add (pieceR _ _ d _ _) (pieceR _ _ d _ _)
    (fun _ _ v z => ⟨l _ _ v z.1,z.2.localize v⟩)
  · intro _ p q
    exact nz (f.symm.trans ((out_definite (q.2 _ (next _)) (p.2 _ (next _))).trans g))
  intro V
  constructor
  · rintro ⟨v,w⟩
    obtain ⟨Z,r⟩ := h V v
    have child {U} (p : Agree B U i) (q : bit U i = bit Z i) : piece s₀ t F (S i) U V := by
      refine ⟨v,fun j z => ?_⟩
      rcases ltS.mp z with rfl|y
      · rw [q]; exact r _ u
      rw [←p _ y];exact w _ y
    rcases bit_cases Z i with z|z
    · exact .inl (child a (g.trans z.symm))
    exact .inr (child b (f.trans z.symm))
  rintro (⟨p,q⟩|⟨p,q⟩)
  · exact ⟨p,fun _ l => by rw [a _ l];exact q _ (trans l (next _))⟩
  exact ⟨p,fun _ l => by rw [b _ l];exact q _ (trans l (next _))⟩

theorem flagged_price (e : N M) (u : Computes (bit P) α) (a : diffuse s₀ α) (n t : N M) :
    stretch (size (flagged e s₀ P α n t) t) n ≤ pow t := by
  let F := flagged e s₀ P α n t
  have b := flagged_stages e s₀ u
  have d : Region M F := stagesRegion b _ _
  let L i Y := stretch (size (piece s₀ t F i Y) t) n ≤ size (trial e P Y i t) t
  have v : L 0 P := by
    apply tree (L:=L) (n:=α n)
    · exact fun i y => (stretchD (pieceSizeD _ _ d i y) (Num.const _)).le
        (trialSizeD (Num.const _) (RV.const _) y i (Num.const _))
    · intro Y
      unfold L
      by_cases h : ∃ V, piece s₀ t F (α n) Y V
      · obtain ⟨V,⟨w,_,c,g⟩,q⟩ := h
        have r : Agree (sample w) Y (α n) := fun _ l => out_definite (c _ l) (q _ l)
        apply cancel_stretch (n:=n)
        rw [←stretch_assoc]
        have z : Region M (fun V => writes s₀ V t (α n) Y) :=
          fun v => writeD _ v (Num.const _) (Num.const _) (RV.const _)
        exact ll (stretch_mono _ (size_mono (pieceR _ _ d _ _) z t fun _ p => p.2))
          (ll (a n t Y) (le_of_lt (over_move r g)))
      rw [size_nil (not_exists.mp h),zero_stretch]
      exact zle _
    intro i X v ih
    obtain ⟨Y,p,g⟩ := Exit.bit_split X i 0 (.inl rfl)
    obtain ⟨Z,q,f⟩ := Exit.bit_split X i 1 (.inr rfl)
    have z : ∀ V, F V → ∃ W, writes s₀ V t (α n) W := by
      rintro V ⟨w,_,r,_⟩
      exact ⟨_,r⟩
    unfold L
    rw [piece_split d (b.localAt _ _) z v p q g f,stretch_add]
    exact ll (sum_mono (ih Y p) (ih Z q)) (trial_children _ _ _ p q g f)
  have eq : piece s₀ t F 0 P = F := by
    funext V
    exact propext ⟨And.left,fun h => ⟨h,fun j r => (lt0 j r).elim⟩⟩
  unfold L at v
  rw [eq] at v
  exact ll v (size_le (trialR _ _ _ _ _) _)
end Edge
