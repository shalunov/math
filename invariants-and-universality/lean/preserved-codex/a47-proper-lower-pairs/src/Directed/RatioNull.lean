import Directed.RatioBudget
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

/-- Every fixed prefix is tested by a tail of finer and finer
observation partitions. The tail may depend on the prefix and input.
The bound l itself is fixed across all prefix lengths. -/
def Low (f : Fn M) (i l : N M) (x : Real M) :=
  ∀ m, ∃ n, ∀ j, n ≤ j → limited f j i (viewAt f j i x) x m l

theorem lowD (h : Inside f) : Requests M (Low f) := by
  intro Γ A _ _ _ i l x
  apply IU823FO.D.allN
  apply IU823FO.D.exN
  apply IU823FO.D.allN
  let m := (Num.norm (V.last A)).up.up
  let n := (Num.norm (V.last A.up)).up
  let j := Num.norm (V.last A.up.up)
  exact (n.le j).imp (limitedD h j i.up.up.up (viewD h j i.up.up.up x.up.up.up)
    x.up.up.up m l.up.up.up)

def exactLow (f : Fn M) (k : N M) (T : N M → Real M → Real M) (i l : N M) (x : Real M) :=
  Low f i l x ∧ ∃ b, ∀ n, b ≤ n → ∀ r, r < k → viewAt f n r x = Cyl (T r x) n

theorem exactLowD (h : Inside f) (k : N M) (g : FamilyD M T) :
    Requests M (exactLow f k T) := by
  intro Γ A _ _ _ i l x
  apply IU823FO.D.and (lowD h i l x)
  apply IU823FO.D.exN
  apply IU823FO.D.allN
  let b := (Num.norm (V.last A)).up
  let n := Num.norm (V.last A.up)
  apply IU823FO.D.imp (b.le n)
  apply IU823FO.D.allN
  let r := Num.norm (V.last A.up.up)
  exact (r.lt (Num.const k)).imp
    ((viewD h n.up r x.up.up.up).eq (cylD (g r x.up.up.up) n.up))

theorem finite_density (ad : AD M) (h : Inside f) (a : Fits f k T) (v : i < k) (l : N M) :
    JointCap (T i) (exactLow f k T i l) (S (S l)) := by
  intro w b p X m
  have e : S (plus b (S l)) = S (plus (S b) l) := by rw [ps,sp]
  rw [ps,e] at p
  let t := plus (plus (S b) l) (plus m (lo w))
  let Z := fun j => onBlock (charged f (plus t j) i X m l w) X m
  have c : ChoiceDef M Z := fun j x =>
    (agreeD (RV.const X) x (Num.const m)).and
      (chargedD h i X m l w ((Num.const t).add j) x)
  have u (j) : Thin (Z j) (S (plus b m)) := by
    rw [←sp]
    apply limited_budget h a v X _ _ _ p
    · exact ll (ll (leP _ _) (leQ _ _)) (leP _ _)
    · exact ll (ll (leQ _ _) (leQ _ _)) (leP _ _)
    exact ll (leP _ _) (leP _ _)
  apply (eventually_thin ad c u).sub
  rintro x ⟨d,⟨y,n,r⟩,s⟩
  obtain ⟨j,q⟩ := y m
  refine ⟨plus n j,fun z g => ⟨d,?_⟩⟩
  have z₀ := r (plus t z) (ll (ll (leP _ _) g) (leQ _ _)) i v
  have z₁ := q (plus t z) (ll (ll (leQ _ _) g) (leQ _ _))
  apply offered z₀ (ll (ll (leQ _ _) (leQ _ _)) (leP _ _)) s
  unfold limited at z₁ ⊢
  rwa [overlap_move _ _ _ _ d]

theorem low_null (ad : AD M) (g : FamilyD M T) (h : Inside f)
    (a : Fits f k T) (v : i < k) (u : ∀ Y, AE (fun x => T i x ≠ Y)) :
    AE (fun x => ¬ ∃ l, Low f i l x) := by
  have q : ChoiceDef M (fun l x => ¬exactLow f k T i l x) :=
    fun l x => (exactLowD h k g (Num.const i) l x).neg
  have z (l) : AE (fun x => ¬exactLow f k T i l x) :=
    cap_null ad (fun x => g (Num.const _) x)
      (fun x => exactLowD h k g (Num.const i) (Num.const l) x)
      u (finite_density ad h a v _)
  apply ((all_fair ad q z).both (fits_eventually ad g h a)).mono
  rintro x ⟨r,s⟩ ⟨l,p⟩
  exact r l ⟨p,s⟩

end Predictor

end Directed
