import RR.ModelConcat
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

/-- Uniform positive enumeration on an arbitrary input record. -/
def Test (P : N M → Real M → Prop) := ∃ p : Op M, ∀ i x, P i x ↔ Hits p x i

theorem Test.congr (p : Test P) (e : ∀ i x, P i x ↔ Q i x) : Test Q := by
  obtain ⟨d,g⟩ := p
  exact ⟨d,fun i x => (e i x).symm.trans (g i x)⟩

theorem Test.definition (p : Test P) : ChoiceDef M P := by
  obtain ⟨d,g⟩ := p
  intro Γ A i x t v
  exact (hitsD d v t).congr fun z => (g _ _).symm

theorem Test.pre (p : Test P) (u : Computes (Null M) a) :
    Test (fun i => P (a i)) := by
  obtain ⟨d,g⟩ := p
  let k := fun i : N M => cp (a (lo i)) (hi i)
  have t : Computes (Null M) k := (u.ap ident.left).pair ident.right
  refine ⟨⟨fun i => d.live (k i),fun i => d.need (k i),d.test.pre t,d.asks.ap t⟩,?_⟩
  intro i x
  simp only [g,Hits,Fires,k,lo_cp,hi_cp]

theorem test_check {P : N M → Prop} (p : Check (Null M) P) :
    Test (fun i _ => P i) := by
  refine ⟨⟨fun i => P (lo i),fun _ => cp 0 0,p.pre ident.left,kon _⟩,?_⟩
  intro i x
  simp only [Hits,Fires,Shows,lo_cp]
  exact ⟨fun h => ⟨0,h,fun j t => (lt0 j t).elim⟩,fun ⟨_,g,_⟩ => g⟩

theorem test_bit (p : Computes (Null M) a) :
    Test (fun i x => bit x (a i) = 1) := by
  let w := fun i => tab 1 (fun _ => a (lo i))
  have t : Computes (Null M) w :=
    Computes.tab (r:=fun i _ => a (lo i)) (kon _) (p.ap ident.left.left)
  refine ⟨⟨fun _ => (0:N M) = 0,w,Check.eq (kon _) (kon _),t⟩,?_⟩
  intro i x
  simp only [Hits,Fires,Shows,w,lo_tab,lo_cp,true_and]
  constructor
  · intro h
    refine ⟨0,fun j l => ?_⟩
    rwa [look_tab (inside_const _) l]
  rintro ⟨k,h⟩
  have t := h 0 (next _)
  rwa [look_tab (inside_const _) (show (0 : N M) < 1 from next _)] at t

theorem Test.both (p : Test P) (q : Test Q) : Test (fun i x => P i x ∧ Q i x) := by
  obtain ⟨v,g⟩ := p
  obtain ⟨w,h⟩ := q
  let t := fun i : N M => cp (lo i) (lo (hi i))
  let s := fun i : N M => cp (lo i) (hi (hi i))
  have u : Computes (Null M) t := ident.left.pair ident.right.left
  have z : Computes (Null M) s := ident.left.pair ident.right.right
  refine ⟨⟨fun i => v.live (t i) ∧ w.live (s i),fun i => cat (v.need (t i)) (w.need (s i)),
    (v.test.pre u).both (w.test.pre z),catPC (v.asks.ap u) (w.asks.ap z)⟩,?_⟩
  intro i x
  simp only [g,h,Hits,Fires,t,s,lo_cp,hi_cp,cat_iff]
  constructor
  · rintro ⟨⟨j,a,b⟩,⟨k,c,d⟩⟩
    exact ⟨cp j k,by simp only [lo_cp,hi_cp];exact ⟨⟨a,c⟩,b,d⟩⟩
  rintro ⟨e,⟨a,c⟩,b,d⟩
  exact ⟨⟨lo e,a,b⟩,hi e,c,d⟩

theorem Test.ex {F : N M → N M → Real M → Prop}
    (p : Test (fun i => F (lo i) (hi i))) : Test (fun i x => ∃ j, F i j x) := by
  obtain ⟨d,g⟩ := p
  let u := fun i : N M => cp (cp (lo i) (lo (hi i))) (hi (hi i))
  have z : Computes (Null M) u := (ident.left.pair ident.right.left).pair ident.right.right
  refine ⟨⟨fun i => d.live (u i),fun i => d.need (u i),d.test.pre z,d.asks.ap z⟩,?_⟩
  intro i x
  have h (j) : F i j x ↔ Hits d x (cp i j) := by simpa only [lo_cp,hi_cp] using g (cp i j) x
  simp only [h,Hits,Fires,u,lo_cp,hi_cp]
  exact ⟨fun ⟨a,b,c⟩ => ⟨cp a b,by simpa only [lo_cp,hi_cp] using c⟩,
    fun ⟨j,k⟩ => ⟨lo j,hi j,k⟩⟩

end Listing
end RR.Internal
