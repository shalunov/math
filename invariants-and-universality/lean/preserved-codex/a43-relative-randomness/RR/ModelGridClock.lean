import RR.ModelGridBrief
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

open Energy
variable {o : Op M} {e : N M} {baseTape : Real M}

open Representation Joint
variable {B R T U X Y : Real M} {p₁ q₁ : Op M}

variable {x₀ : Γ → Real M}
def Quick (B R : Real M) (q p : Op M) (j n : N M) (x : Real M) :=
  ∃ w, lo w ≤ n ∧ Brief (pull q) B (cp j w) n x ∧
    Shows (queries w) (Listing.run (readColumn p) (data R x))

theorem quickD (B R : Real M) (q p : Op M) (a : Num A i) (b : Num A j) (v : RV A x₀) :
    D A (fun z => Quick B R q p (i z) (j z) (x₀ z)) := by
  apply D.exN
  let w := Num.norm (V.last A)
  let d := (FnV.fixed (queriesPC ident (M:=M)).1).call w
  apply D.and (w.lo.le b.up)
  refine D.and ?_ (Consumer.showsD d (Consumer.runD (readColumn p) (dataD R v.up)))
  apply D.exN
  let z := Num.norm (V.last A.up)
  let u := a.up.up.cp w.up
  have h := (FnV.fixed (pull q).asks.1).call (u.cp z)
  apply D.and (Consumer.firesD (pull q) (dataD B v.up.up) u z)
  apply D.allN
  let t := Num.norm (V.last A.up.up)
  exact (t.lt h.lo.up).imp ((h.up.look t).lt b.up.up.up)

theorem quick_code (B R : Real M) (q p : Op M) (l : N M) :
    ∃ H, (∀ j x, OpenAt H j x ↔ FailedAt B R q p j x) ∧
      ∀ j n x, stage H j n x → l ≤ n ∧ ∀ t, n ≤ t → Timed B R (trim q t) p j n x := by
  let T := fun j w => l ≤ lo w ∧ ∀ x : Real M, InCyl x w → Quick B R q p j (lo w) x
  let f := Num.norm (V.root M)
  let x := RV.view (V.last (base M))
  obtain ⟨U,e⟩ := mark_set T (by
    apply D.and ((Num.const _).le f.hi.lo)
    apply allR
    exact (inCylD x f.hi.up).imp (quickD B R q p f.lo.up f.hi.lo.up x))
  refine ⟨U,fun j a => ⟨?_,?_⟩,?_⟩
  · rintro ⟨w,b,c⟩
    obtain ⟨v,_,u,y⟩ := ((e _ _).mp b).2 a c
    exact ⟨v,(Representation.hits_iff _ _ _ _).mpr ⟨_,u⟩,y⟩
  · rintro ⟨w,u,v⟩
    obtain ⟨n,h⟩ := batch_open R (readColumn p) (queries w) a v
    obtain ⟨m,b⟩ := (Representation.hits_iff _ _ _ _).mp u
    let t := plus l (plus n (plus m (lo w)))
    refine ⟨_,(e _ _).mpr ?_,own a t⟩
    unfold T
    rw [show lo (Cyl a t) = t by rw [Cyl,lo_tab]]
    have i : plus m (lo w) ≤ t := ll (leQ _ _) (leQ _ _)
    have r := ll (leP _ _) i
    exact ⟨leP _ _,fun y g => ⟨w,ll (leQ _ _) i,brief_transfer b r ((agreeCyl g).mono r),
      h y ((agreeCyl g).mono (ll (leP _ _) (leQ _ _)))⟩⟩
  rintro j n a ⟨w,u,b,c⟩
  obtain ⟨z,h⟩ := (e _ _).mp b
  obtain ⟨v,m,y,r⟩ := h _ c
  exact ⟨ll z u,fun t i => ⟨v,ll m u,(trim_pull _ _ _ _ _).mpr
    (brief_transfer y (ll u i) (fun _ _ => rfl)),r⟩⟩

end RR.Internal.Cubical
