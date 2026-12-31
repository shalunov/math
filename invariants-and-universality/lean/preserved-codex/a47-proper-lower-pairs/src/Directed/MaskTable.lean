import Directed.MaskLookup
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


namespace MaskRead
open RR.Internal.Consumer RR.Internal.Listing.Path
variable {D : Real M → Prop} {F : Real M → Real M}
variable {L : Engine M} {r : Op M}
set_option maxHeartbeats 1800000
variable {T : N M → Real M → Real M}

def recordsFor (T : N M → Real M → Real M) (k : N M) (x R : Real M) :=
  ∃ i, i < k ∧ T i x = R

theorem recordsD (g : FamilyD M T) (k : N M) : BiRegion M (recordsFor T k) := by
  intro Γ A _ _ x y
  apply IU823FO.D.exN
  let i := Num.norm (V.last A)
  exact (i.lt (Num.const k)).and (Path.eqD (g i x.up) y.up)

def Steps (D : Real M → Prop) (T : N M → Real M → Real M) (k : N M) :=
  ∀ x, D x → ∀ i, i < k → ∀ s, D ((west M).act s x) →
    ∃ j, j < k ∧ TLe (T j ((west M).act s x)) (T i x)

theorem clopen_programs (ad : AD M) (g : FamilyD M T) (a : AE D)
    (v : Separates D k T) (p : Steps D T k) (m n : N M) :
    ∃ (U : Real M) (r : Op M), Bound U n ∧
      (∀ x, ¬OpenAt U n x → D x) ∧
      Transition (fun x => ¬OpenAt U n x) (recordsFor T k) m r := by
  let P := fun z x => bit (T (lo z) x) (lo (hi z)) = hi (hi z)
  have l : ChoiceDef M P := fun i x => (bitD (g i.lo x) i.hi.lo).eq i.hi.hi
  obtain ⟨W,C,b,h⟩ := open_rows ad l (S (S n))
  obtain ⟨V,t,L,e,w⟩ := local_programs ad g k (eight m) (S (S n))
  obtain ⟨U,q,u⟩ := (a (S n)).either (b.either e)
  have z x (o : ¬OpenAt U n x) : D x := not_not.mp fun y => o (u x (.inl y))
  have r : Represents U n C T := by
    intro x c i j d
    have y : ¬OpenAt W 0 x := fun s => c (u x (.inr (.inl s)))
    simpa only [P,lo_cp,hi_cp] using h x y (cp i (cp j d))
  have j : Separates (fun x => ¬OpenAt U n x) k T :=
    fun x y d f => v x y (z _ d) (z _ f)
  obtain ⟨b₀,ref⟩ := inverse_all g r j t
  obtain ⟨Q,c⟩ := program_table g ref (eight m) L
  refine ⟨U,guarded b₀ _ (choose_pc b₀ Q),q,z,?_⟩
  rintro x i R ⟨j,f,rfl⟩ s d y
  have o : ¬OpenAt V 0 x := fun h => i (u x (.inr (.inr h)))
  obtain ⟨l,t,p₀⟩ := w x o j f s d (p x (z _ i) j f s (z _ y))
  exact ⟨_,⟨l,t,rfl⟩,guarded_exact (choose_pc _ _) (c j f x i s d) p₀⟩

open Energy

/-- A countable-to-one family, once numbered by finite tags, gives
one partial decoder for all masks at any chosen internal precision.
The local programs, the closed domain and its size bound are produced
by the proof. -/
theorem tagged_decoder (ad : AD M) (g : FamilyD M T) (a : AE D)
    (v : Separates D k T) (p : Steps D T k)
    (h : ∀ x, D x → ∀ i, i < k → bit (T i x) 0 = bit x (cp 0 0))
    (n : N M) (b : fourthPower M ≤ S n) :
    ∃ p₀, ∀ B, Thin (fun x => ¬ ReadsMask p₀ (recordsFor T k) B x) n := by
  obtain ⟨U,r,t,d,u⟩ := clopen_programs ad g a v p (pow (primaryWidth (S n))) (S (S n))
  apply table_readout b (refl _) (recordsD g k) _ u
  · exact ⟨U,t,fun _ => not_not.mp⟩
  rintro x e R ⟨i,l,rfl⟩
  exact h _ (d x e) i l

end MaskRead

end Directed
