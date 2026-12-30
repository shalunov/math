import J821Approx

/-! Nonnegative dyadic scores on the model's omega. Numerator and
denominator exponent need not be standard, nor are they required to be reduced. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500

structure Dyad (M : Model.{u}) where
  num : N M
  exp : N M

namespace Dyad
variable {a b c d : Dyad M} {p i j k l : N M}

instance : LE (Dyad M) := ⟨fun x y => stretch x.num y.exp ≤ stretch y.num x.exp⟩
instance : LT (Dyad M) := ⟨fun x y => stretch x.num y.exp < stretch y.num x.exp⟩
instance : Add (Dyad M) :=
  ⟨fun x y => ⟨plus (stretch x.num y.exp) (stretch y.num x.exp),plus x.exp y.exp⟩⟩
instance : Zero (Dyad M) := ⟨⟨0,0⟩⟩

def unit (i : N M) : Dyad M := ⟨1,i⟩
def At (x : Dyad M) (p v : N M) := stretch x.num p = stretch v x.exp

theorem own (x : Dyad M) : x.At x.exp x.num := rfl

theorem At.up (u : a.At p i) (n : N M) : a.At (plus p n) (stretch i n) := by
  unfold At at *
  rw [stretch_assoc,u,stretch_swap]

theorem At.up' (u : a.At p i) (n : N M) : a.At (plus n p) (stretch i n) := by
  rw [comm]
  exact u.up _

theorem common₂ (a b : Dyad M) :
    ∃ p i j, a.At p i ∧ b.At p j :=
  ⟨_,_,_,(own a).up b.exp,(own b).up' a.exp⟩

theorem common₃ (a b c : Dyad M) :
    ∃ p i j k, a.At p i ∧ b.At p j ∧ c.At p k := by
  obtain ⟨p,i,j,u,v⟩ := common₂ a b
  exact ⟨_,_,_,_,u.up c.exp,v.up c.exp,(own c).up' p⟩

theorem common₄ (a b c d : Dyad M) :
    ∃ p i j k l, a.At p i ∧ b.At p j ∧ c.At p k ∧ d.At p l := by
  obtain ⟨p,i,j,k,u,v,w⟩ := common₃ a b c
  exact ⟨_,_,_,_,_,u.up d.exp,v.up d.exp,w.up d.exp,(own d).up' p⟩

theorem At.add (u : a.At p i) (v : b.At p j) : (a+b).At p (plus i j) := by
  unfold At at *
  change stretch (plus (stretch a.num b.exp) (stretch b.num a.exp)) p =
    stretch (plus i j) (plus a.exp b.exp)
  rw [stretch_add,stretch_swap a.num,stretch_swap b.num,u,v,
    stretch_swap j,stretch_assoc,stretch_add,stretch_add]

theorem At.le (u : a.At p i) (v : b.At p j) : a ≤ b ↔ i ≤ j := by
  unfold At at *
  change stretch a.num b.exp ≤ stretch b.num a.exp ↔ _
  have e : stretch (stretch a.num b.exp) p = stretch i (plus a.exp b.exp) := by
    rw [stretch_swap,u,stretch_assoc]
  have f : stretch (stretch b.num a.exp) p = stretch j (plus a.exp b.exp) := by
    rw [stretch_swap,v,comm,stretch_assoc]
  constructor
  · intro h
    have m := stretch_mono p h
    rw [e,f] at m
    exact cancel_stretch m
  · intro h
    have m := stretch_mono (plus a.exp b.exp) h
    rw [← e,← f] at m
    exact cancel_stretch m

theorem total' (a b : Dyad M) : a ≤ b ∨ b < a := total _ _
theorem not_lt (h : a ≤ b) : ¬ b < a := nlt h
theorem At.lt (u : a.At p i) (v : b.At p j) : a < b ↔ i < j :=
  ⟨fun h => (split_lt i j).resolve_right fun m => not_lt ((v.le u).mpr m) h,
   fun h => (total' b a).resolve_left fun m => nlt ((v.le u).mp m) h⟩

theorem le_self (a : Dyad M) : a ≤ a := refl _
theorem le_of (h : a < b) : a ≤ b := le_of_lt h
theorem le_le (h : a ≤ b) (g : b ≤ c) : a ≤ c := by
  obtain ⟨_,_,_,_,u,v,w⟩ := common₃ a b c
  exact (u.le w).mpr (ll ((u.le v).mp h) ((v.le w).mp g))
theorem le_lt (h : a ≤ b) (g : b < c) : a < c := by
  obtain ⟨_,_,_,_,u,v,w⟩ := common₃ a b c
  exact (u.lt w).mpr (llt ((u.le v).mp h) ((v.lt w).mp g))
theorem lt_le (h : a < b) (g : b ≤ c) : a < c := by
  obtain ⟨_,_,_,_,u,v,w⟩ := common₃ a b c
  exact (u.lt w).mpr (tll ((u.lt v).mp h) ((v.le w).mp g))

theorem mono (h : a ≤ b) (g : c ≤ d) : a+c ≤ b+d := by
  obtain ⟨_,_,_,_,_,u,v,w,t⟩ := common₄ a b c d
  exact ((u.add w).le (v.add t)).mpr (sum_mono ((u.le v).mp h) ((w.le t).mp g))

theorem add_lt (h : a < b) (c : Dyad M) : c+a < c+b := by
  obtain ⟨_,_,_,_,u,v,w⟩ := common₃ a b c
  exact ((w.add u).lt (w.add v)).mpr (strictR _ ((u.lt v).mp h))

theorem sub_le (h : c+a ≤ c+b) : a ≤ b := by
  obtain ⟨_,_,_,_,u,v,w⟩ := common₃ a b c
  exact (u.le v).mpr (drop_add (((w.add u).le (w.add v)).mp h))

theorem add_right (a b : Dyad M) : a ≤ a+b := by
  obtain ⟨_,_,_,u,v⟩ := common₂ a b
  exact (u.le (u.add v)).mpr (leP _ _)

theorem add_left (a b : Dyad M) : b ≤ a+b := by
  obtain ⟨_,_,_,u,v⟩ := common₂ a b
  exact (v.le (u.add v)).mpr (leQ _ _)

theorem assoc (a b c : Dyad M) : (a+b)+c ≤ a+(b+c) := by
  obtain ⟨_,_,_,_,u,v,w⟩ := common₃ a b c
  exact (((u.add v).add w).le (u.add (v.add w))).mpr (.inl (add_assoc _ _ _))

theorem assoc' (a b c : Dyad M) : a+(b+c) ≤ (a+b)+c := by
  obtain ⟨_,_,_,_,u,v,w⟩ := common₃ a b c
  exact ((u.add (v.add w)).le ((u.add v).add w)).mpr (.inl (add_assoc _ _ _).symm)

theorem swap (a b : Dyad M) : a+b ≤ b+a := by
  obtain ⟨_,_,_,u,v⟩ := common₂ a b
  exact ((u.add v).le (v.add u)).mpr (.inl (comm _ _))

theorem same {x y p : N M} :
    (⟨x,p⟩ : Dyad M) ≤ ⟨y,p⟩ ↔ x ≤ y := (own _).le (own _)
theorem same_lt {x y p : N M} :
    (⟨x,p⟩ : Dyad M) < ⟨y,p⟩ ↔ x < y := (own _).lt (own _)

end Dyad
end FirstJump.Internal.Estimates
