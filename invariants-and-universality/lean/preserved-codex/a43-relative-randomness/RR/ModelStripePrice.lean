import RR.ModelStagePair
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
namespace Shift

namespace Energy
variable {F H : Real M → N M} {c : Coins m} {Y : Γ → Real M} {r : Rays M}

local instance : Std.Associative (@plus M) := ⟨add_assoc⟩
local instance : Std.Commutative (@plus M) := ⟨comm⟩
local instance : Std.Associative (@times M) := ⟨fun a b c => (Grid.chain a b c).symm⟩
local instance : Std.Commutative (@times M) := ⟨times_comm⟩
variable {U W₁ : Real M → N M}

open Reading Path
variable {B V₀ a₀ : Real M} {b d h C w l : N M} {I K : Γ → N M} {X Z : Γ → Real M}

open Trial
variable {α β γ δ ε ι : Fn M} {p q R : Op M} {g : Real M → Real M}

variable {J : Bi M} {G : Real M → Prop} {t v : N M}

variable {E A₀ : Real M} {o : N M}

theorem admits (u : Rectifies B a₀ m E A₀ o)
    (v : ¬Agree a₀ x m ∨ OpenAt E 0 (join x y) ∨ OpenAt A₀ o (join x y)) :
    ∃ j, rect B j x y := by
  rcases v with t|t
  · exact ⟨m,m,refl _,(u _ _ _).mpr ⟨refl _,.inl t⟩⟩
  obtain ⟨j,s⟩ := stripe_hit t
  exact ⟨plus m j,_,refl _,(u _ _ _).mpr ⟨leP _ _,.inr (stripe_up (leQ _ _) s)⟩⟩

theorem admits_true (s : Separates J v i E A₀) (u : Rectifies B (sample v) 0 E A₀ 0) :
    EnclosesTrue J v i B := by
  intro x y t
  apply admits u
  by_cases e : OpenAt E 0 (join x y)
  · exact .inr (.inl e)
  exact .inr (.inr ((s _ e).1.mp ((paired_iff ..).mpr t)))

theorem admits_false (s : Separates J v i E A₀) (u : Rectifies B (sample v) (lo v) E A₀ 1) :
    EnclosesFalse J i B := by
  intro x y t
  apply admits u
  by_cases g : Agree (sample v) x (lo v)
  · by_cases e : OpenAt E 0 (join x y)
    · exact .inr (.inl e)
    exact .inr (.inr ((s _ e).2.mp (fun h =>
      t (((paired_iff ..).mp h).resolve_left (fun z => z g)))))
  exact .inl g

def zip (n w : N M) := Cyl (join (sample (lo w)) (sample (hi w))) (ev n)
theorem zip_in (n : N M) : Inside (zip n) :=
  let w := Num.norm (V.root M)
  graph_exists (cylD ((sampleD w.lo).join (sampleD w.hi)) (Num.const _))

theorem zip_eq (n : N M) (x y : Real M) :
    zip n (cp (Cyl x n) (Cyl y n)) = Cyl (join x y) (ev n) := by
  rw [zip,lo_cp,hi_cp]
  exact (cyl_eq (join_agree (agreeCyl (sample_mem _)) (agreeCyl (sample_mem _)))).symm

theorem stripe_price (u : Rectifies B a₀ m E A₀ o) (n : N M) :
    jointCost B a₀ m n ≤ size (stripe E A₀ o n) (ev n) := by
  apply (rect_card _ _ _ _).le (size_card (stripeR _ _ _ _) _) (zip_in n)
  · rintro _ ⟨x,y,rfl,e,j,l,t⟩
    rw [zip_eq]
    exact ⟨_,rfl,stripe_up l (((u _ _ _).mp t).2.resolve_left (fun p => p e))⟩
  rintro _ _ ⟨x,y,rfl,_⟩ ⟨r,s,rfl,_⟩ h
  rw [zip_eq,zip_eq] at h
  have t : InCyl (join r s) (Cyl (join x y) (ev n)) := by rw [h];exact own _ _
  obtain ⟨a,b⟩ := agree_parts (agreeCyl t)
  rw [cyl_eq a,cyl_eq b]

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
