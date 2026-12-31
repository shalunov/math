import Inverse.Cuts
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

/-- Only numerical indices need be tested. The decoder never takes
an upper degree, meet, degree map or cutoff as an extra parameter. -/
theorem below_index (h : TLe Y T) : ∃ i, Program.readout T i = Y := by
  obtain ⟨i,w⟩ := Finite.compile h
  exact ⟨i,Program.readout_exact w⟩

theorem baseD (a : RV A x) (b : RV A y) (c : RV A z) :
    D A (fun w => Base (x w) (y w) (z w)) := by
  apply (D.TLe a c).and
  apply D.exR
  let r := RV.view (V.last A)
  exact (mlD c.up r).and ((V.degree (c.up.join r)).eq (V.degree b.up))

theorem base_indices (C T Y : Real M) : Base C T Y ↔ TLe C Y ∧
    ∃ j, MartinLof Y (Program.readout T j) ∧
      degree (join Y (Program.readout T j)) = degree T := by
  constructor
  · rintro ⟨u,Z,m,t⟩
    obtain ⟨j,p⟩ := below_index ((join_r Y Z).trans ((degree_eq _ _).mp t).1)
    exact ⟨u,j,by rw [p]; exact ⟨m,t⟩⟩
  exact fun ⟨u,_,v⟩ => ⟨u,_,v⟩

def accepts (C T : Real M) (i : N M) :=
  Base C T (Program.readout T i) ∧
    ∀ j, Base C T (Program.readout T j) → TLe (Program.readout T i) (Program.readout T j)

theorem acceptsD (a : RV A x) (b : RV A y) (c : Num A p) :
    D A (fun w => accepts (x w) (y w) (p w)) := by
  let r := Program.readoutD b c
  apply (baseD a b r).and
  apply D.allN
  let s := Program.readoutD b.up (Num.norm (V.last A))
  exact (baseD a.up b.up s).imp (D.TLe r.up s)

theorem accepts_iff : accepts C T i ↔ Least C T (Program.readout T i) := by
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,fun V v => ?_⟩
    obtain ⟨j,rfl⟩ := below_index v.below
    exact b _ v
  exact fun h => ⟨h.1,fun _ => h.2 _⟩

def selected (C T : Real M) := Program.readout T (minim (accepts C T))

theorem selected_iff :
    Least C T Y ↔ (∃ i, accepts C T i) ∧ degree (selected C T) = degree Y := by
  have u (t : ∃ i, accepts C T i) : Least C T (selected C T) :=
    accepts_iff.mp (min_spec (P:=accepts C T)
      (fun i => acceptsD (RV.const C) (RV.const T) i) t).1
  constructor
  · intro h
    obtain ⟨i,w⟩ := below_index h.1.below
    have t : ∃ i, accepts C T i := ⟨i,accepts_iff.mpr (by rw [w]; exact h)⟩
    exact ⟨t,(degree_eq _ _).mpr ⟨(u t).2 _ h.1,h.2 _ (u t).1⟩⟩
  exact fun ⟨t,v⟩ => (u t).chg rfl rfl v

def decoder (C E : Real M) : Option (Real M × Real M) :=
  let T := join C E
  if (∃ i, accepts C T i) ∧ (∃ i, accepts E T i)
  then some (selected C T,selected E T) else none

theorem decoder_spec : Pair C B Y Z ↔
    ∃ U V, decoder C B = some (U,V) ∧ degree U = degree Y ∧ degree V = degree Z := by
  unfold Pair
  rw [selected_iff,selected_iff]
  simp only [decoder]
  split
  · rename_i t
    simp only [Option.some.injEq,Prod.mk.injEq]
    constructor
    · exact fun h => ⟨_,_,⟨rfl,rfl⟩,h.1.2,h.2.2⟩
    rintro ⟨u,v,⟨rfl,rfl⟩,p,q⟩
    exact ⟨⟨t.1,p⟩,t.2,q⟩
  rename_i n
  exact iff_of_false (fun h => n ⟨h.1.1,h.2.1⟩) (by simp)

theorem decoder_none : decoder C B = none ↔ ¬ ∃ Y Z, Pair C B Y Z := by
  constructor
  · rintro h ⟨Y,Z,p⟩
    obtain ⟨u,v,e,_⟩ := decoder_spec.mp p
    rw [h] at e
    contradiction
  intro h
  cases t : decoder C B with
  | none => rfl
  | some p => exact (h ⟨_,_,decoder_spec.mpr ⟨p.1,p.2,t,rfl,rfl⟩⟩).elim

theorem row_read {D₀ : M.obj} (h : Row Q Y X D₀) (i j : N M) :
    decoder (entry M D₀ i) (entry M D₀ j) = none :=
  decoder_none.mpr (same_row h i j)

end Inverse
