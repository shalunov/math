import RR.ModelTree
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

open Reading
variable {U W r : Real M} {a' : Real M} {t l b : N M}
variable {B : Bi M} {G : Real M → Prop} {H : Real M → Real M}

def rect (U : Real M) (n : N M) (x y : Real M) :=
  ∃ j, j ≤ n ∧ Mark U (Cyl x j) (Cyl y j)

theorem rectD {V X Y : Γ → Real M} {I : Γ → N M} (v : RV A V)
    (n : Num A I) (x : RV A X) (y : RV A Y) :
    D A (fun z => rect (V z) (I z) (X z) (Y z)) := by
  apply D.exN
  let j := Num.norm (IU823FO.V.last A)
  exact (j.le n.up).and (markD v.up (cylD x.up j) (cylD y.up j))

theorem rect_up (h : m ≤ n) (v : rect U m x y) : rect U n x y :=
  let ⟨j,t,d⟩ := v
  ⟨j,ll t h,d⟩

theorem rect_local (u : Agree x z n) (v : Agree y r n)
    (e : rect U n x y) : rect U n z r := by
  obtain ⟨j,t,d⟩ := e
  exact ⟨j,t,by rw [←cyl_eq (u.mono t),←cyl_eq (v.mono t)];exact d⟩

def joint (U a : Real M) (m n w : N M) :=
  ∃ x y, w = cp (Cyl x n) (Cyl y n) ∧ Agree a x m ∧ rect U n x y

def jointCost (U a : Real M) (m n : N M) := count (joint U a m n)

theorem jointD {V X : Γ → Real M} {I J L : Γ → N M} (v : RV A V)
    (x : RV A X) (a : Num A I) (b : Num A J) (k : Num A L) :
    D A (fun z => joint (V z) (X z) (I z) (J z) (L z)) := by
  apply D.exR
  apply D.exR
  let i := (RV.view (IU823FO.V.last A)).up
  let j := RV.view (IU823FO.V.last A.up)
  exact (k.up.up.eq ((cylD i b.up.up).cp (cylD j b.up.up))).and
    ((agreeD x.up.up i a.up.up).and (rectD v.up.up b.up.up i j))

theorem costD {V X : Γ → Real M} {I J : Γ → N M} (v : RV A V)
    (x : RV A X) (a : Num A I) (b : Num A J) :
    Num A (fun z => jointCost (V z) (X z) (I z) (J z)) :=
  countD (P:=fun z => joint (V z) (X z) (I z) (J z))
    (jointD v.up x.up a.up b.up (Num.norm (IU823FO.V.last _)))

theorem rect_card (U a : Real M) (m n : N M) :
    Card (joint U a m n) (jointCost U a m n) := by
  apply counted (fun t => jointD (RV.const _) (RV.const _) (Num.const _) (Num.const _) t)
  obtain ⟨b,h⟩ := (copy_count (P:=Level n) (fun j => levelD (Num.const _) j)
    (level_count n) n).bounded
  exact ⟨b,fun z ⟨x,y,e,_⟩ => h z ⟨_,_,e,⟨x,rfl⟩,⟨y,rfl⟩⟩⟩

theorem rect_lower {P : Real M → Prop} (p : Region M P)
    (h : ∀ x, P x → ∀ y, rect U n x y) (a : Real M) (m : N M) :
    stretch (amt P a m n) n ≤ jointCost U a m n := by
  have t : Region M (onBlock P a m) := blockR p _ _
  apply (copy_count (slice_local t n) (size_card t n) n).subset (rect_card U a m n)
  rintro _ ⟨_,_,rfl,⟨x,rfl,u,v⟩,⟨y,rfl⟩⟩
  exact ⟨x,y,rfl,u,h _ v _⟩

theorem rect_upper {P : Real M → Prop} (p : Region M P)
    (h : ∀ x y, rect U n x y → P x) (a : Real M) (m : N M) :
    jointCost U a m n ≤ stretch (amt P a m n) n := by
  have t : Region M (onBlock P a m) := blockR p _ _
  apply (rect_card U a m n).subset (copy_count (slice_local t n) (size_card t n) n)
  rintro _ ⟨x,y,rfl,u,v⟩
  exact ⟨_,_,rfl,⟨x,rfl,u,h _ _ v⟩,⟨y,rfl⟩⟩

end Lottery

end Listing
end RR.Internal
