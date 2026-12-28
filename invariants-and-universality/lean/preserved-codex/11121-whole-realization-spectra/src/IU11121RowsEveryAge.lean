import IU11121RowsFirstAge
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

theorem Schedule.every_age (sc : Schedule D₀ book r X V.omega f)
    (first : HasAge V f i α.val V.empty) (b : Iℕ V) :
    HasAge V f i (α+b).val b.val := by
  have ind := V.induct (push α.val (push f (V.env i))) (fun z =>
    ∃ t, NatAdd V.toSets (z 1) (z 0) t ∧ HasAge V (z 2) (z 3) t (z 0))
    (by repeat' first | apply codeNatAdd | apply ageD | apply D.some | apply D.both)
  have ex : ∃ t, NatAdd V.toSets α.val b.val t ∧ HasAge V f i t b.val := by
    refine ind ?_ ?_ _ b.num
    · exact ⟨_,plus_spec α 0,by rw [add_zero];exact first⟩
    rintro n mn ⟨t,ad,ha⟩
    let a : Iℕ V := ⟨n,mn⟩
    obtain rfl := (add_iff (A:=α) (B:=a)).mp ad
    obtain ⟨_,_,_,_,_,_,m⟩ := sc.entry (α+a).num
    obtain ⟨_,_,_,_,_,_,v⟩ := sc.entry (α+a+1).num
    have lt : α+a < α+a+1 := lt_add_of_pos_right _ ProductSpace.N.one_pos
    have ages := ((v.prior _ _ _ _ _ _ _ (ProductSpace.N.lt.mp lt) m.entry).2
      (next_val (α+a))).1
    change ∃ t, NatAdd V.toSets α.val (V.succ a.val) t ∧ HasAge V f i t (V.succ a.val)
    rw [← next_val]
    refine ⟨_,plus_spec α (a+1),?_⟩
    rw [← add_assoc,next_val a]
    exact (sc.age v).mpr (ages.2.1 _ _ ((sc.age m).mp ha))
  obtain ⟨t,ad,ha⟩ := ex
  rwa [← (add_iff (A:=α) (B:=b)).mp ad]

def Records (d : MeasuredIteration V Z J) (book : ScaleBook d) (r X f g : V.obj) :=
  ∀ n, V.mem n V.omega → ∃ F h a S B, EntryData d book r X f n (V.app g n) F h a S B

theorem Records.valid (re : Records D₀ book r X f g) (a : Iℕ V) :
    D₀.order.valid (V.app g a.val) := by
  obtain ⟨_,_,_,_,_,e⟩ := re _ a.num
  exact e.root.1

theorem Records.descending (re : Records D₀ book r X f g)
    (a b : Iℕ V) (le : a ≤ b) :
    Forcing.Refines D₀.order (V.app g b.val) (V.app g a.val) := by
  rcases eq_or_lt_of_le le with e|lt
  · subst b
    exact ⟨re.valid a,re.valid a,D₀.order.refl _ (re.valid a)⟩
  obtain ⟨_,_,_,_,_,u⟩ := re _ a.num
  obtain ⟨_,_,_,_,_,v⟩ := re _ b.num
  exact (v.prior _ _ _ _ _ _ _ (ProductSpace.N.lt.mp lt) u.entry).1

end
end IU11121.Spectra.FreshRows
