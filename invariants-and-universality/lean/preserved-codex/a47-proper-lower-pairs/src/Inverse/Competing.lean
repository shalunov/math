import Inverse.RowCodes
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

variable {D₀ G₀ H : M.obj} {J : Real M → M.obj}

/-- A numerical obstruction at an actual degree, using the same
enumeration of oracle programs as the decoder. The reverse computation
here recovers the whole upper name. -/
def obstruction (C T Y : Real M) (i j k : N M) :=
  let U := Program.readout T i
  let W := Program.readout T j
  Finite.Implements T i (bit U) ∧ Finite.Implements T j (bit W) ∧
    Finite.Implements (join U W) k (bit T) ∧
    TLe U T ∧ TLe W T ∧ TLe T (join U W) ∧ TLe C U ∧ MartinLof U W ∧ ¬TLe Y U

def blocked (C T Y : Real M) := ∃ i j k, obstruction C T Y i j k

theorem blocked_iff : blocked C T Y ↔ ∃ U, Base C T U ∧ ¬ TLe Y U := by
  constructor
  · rintro ⟨i,j,k,_,_,_,a,b,c,d,e,f⟩
    exact ⟨_,⟨d,_,e,(degree_eq _ _).mpr ⟨join_le a b,c⟩⟩,f⟩
  rintro ⟨u,⟨d,w,e,h⟩,n⟩
  obtain ⟨l,r⟩ := (degree_eq _ _).mp h
  have a := (join_l _ _).trans l
  have b := (join_r _ _).trans l
  obtain ⟨i,p⟩ := Finite.compile a
  obtain ⟨j,q⟩ := Finite.compile b
  obtain ⟨k,v⟩ := Finite.compile r
  refine ⟨i,j,k,?_⟩
  simp only [obstruction,Program.readout_exact p,Program.readout_exact q]
  exact ⟨p,q,v,a,b,r,d,e,n⟩

theorem least_test (a : Base C T Y) : Least C T Y ↔ ¬ blocked C T Y :=
  ⟨fun h t => by
     obtain ⟨u,w,v⟩ := blocked_iff.mp t
     exact v (h.2 u w),
   fun h => ⟨a,fun U u => not_not.mp fun v => h (blocked_iff.mpr ⟨U,u,v⟩)⟩⟩

/-- A failed comparison at an actual root supplies the three concrete
program evaluations used by the published weak-randomness reduction.
In particular the obstruction is independent of the choice of root. -/
theorem localize (a : blocked C T Y) (b : degree B = degree C)
    (g : degree (join B G) = degree Y) (r : degree (join (join B G) R) = degree T) :
    ∃ i j k U W,
      Finite.Implements (join (join B G) R) i (bit U) ∧
      Finite.Implements (join (join B G) R) j (bit W) ∧
      Finite.Implements (join (join B U) W) k (bit G) ∧
      MartinLof (join B U) W ∧ ¬TLe G (join B U) := by
  obtain ⟨u,⟨l,w,m,h⟩,n⟩ := blocked_iff.mp a
  have t := ((degree_eq _ _).mp b).1.trans l
  have d := join_le t (TLe.refl u)
  have s := ((degree_eq _ _).mp (h.trans r.symm)).1
  have c : TLe G (join (join B u) w) :=
    (join_r B G).trans ((join_l _ _).trans (((degree_eq _ _).mp (r.trans h.symm)).1.trans
      (join_le ((join_r _ _).trans (join_l _ _)) (join_r _ _))))
  obtain ⟨i,p⟩ := Finite.compile ((join_l _ _).trans s)
  obtain ⟨j,q⟩ := Finite.compile ((join_r _ _).trans s)
  obtain ⟨k,z⟩ := Finite.compile c
  exact ⟨i,j,k,u,w,p,q,z,random_down d m,fun v =>
    n (((degree_eq _ _).mp g).2.trans (join_le t (v.trans d)))⟩

theorem compare_rows (a : board J B P R T X Z G₀) (h : rows B X Z G₀ H)
    (e : i ≠ j) (s t : N M) :
    let C := memberAt (entry M H i) s
    let E := memberAt (entry M H j) t
    (∃ U V, decoder C E = some (U,V) ∧ degree U = degree (entry M G₀ i) ∧
      degree V = degree (entry M G₀ j)) ↔
      ¬ blocked C T (entry M G₀ i) ∧ ¬ blocked E T (entry M G₀ j) := by
  obtain ⟨p,u,v⟩ := lower_pair a h e s t
  dsimp only
  rw [←decoder_spec,←least_test (u.chg (TLe.refl _) p rfl),
    ←least_test (v.chg (TLe.refl _) p rfl)]
  exact ⟨fun l => ⟨l.1.chg rfl p rfl,l.2.chg rfl p rfl⟩,
    fun l => ⟨l.1.chg rfl p.symm rfl,l.2.chg rfl p.symm rfl⟩⟩

end Inverse
