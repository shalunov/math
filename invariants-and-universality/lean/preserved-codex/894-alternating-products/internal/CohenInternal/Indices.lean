import CohenInternal.Intersection
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

open Representation (indexed indexedD compile_op)
open Listing.Path (eqD)
variable {x y z r : Γ → Real M}

def Output (e : N M) (B V : Real M) := run (indexed e) (graph B) = graph V

theorem outputD (a : Num C I) (b : RV C x) (v : RV C y) :
    D C (fun t => Output (I t) (x t) (y t)) :=
  eqD (indexedD a (Listing.graphD b)) (Listing.graphD v)

theorem output_iff : TLe X B ↔ ∃ e, Output e B X := by
  constructor
  · intro h
    obtain ⟨p,f⟩ := below_graph h
    obtain ⟨e,t⟩ := compile_op p
    exact ⟨e,(t _).trans f⟩
  rintro ⟨e,u⟩
  exact graph_iff.mp ⟨_,u⟩

def CatFailure (e : N M) (A B G : Real M) :=
  ∃ V S, Output (lo e) (join B G) V ∧ Output (hi e) (join B G) S ∧
    MartinLof (join A V) S ∧ ¬TLe (join V S) B

def MixFailure (e : N M) (A B G R : Real M) :=
  ∃ Z V S, Output (lo e) (join B G) Z ∧ ¬TLe Z B ∧
    Output (lo (hi e)) (join (join B G) R) V ∧
    Output (lo (hi (hi e))) (join (join B G) R) S ∧ MartinLof (join A V) S ∧
    Output (hi (hi (hi e))) (join (join A V) S) Z ∧ ¬TLe Z (join A V)

theorem category_iff (A B G : Real M) : Category A B G ↔ ∀ e, ¬CatFailure e A B G := by
  constructor
  · rintro h e ⟨V,S,f,g,m,t⟩
    exact t (h V S (output_iff.mpr ⟨_,f⟩) (output_iff.mpr ⟨_,g⟩) m)
  intro h V S f g m
  obtain ⟨v,u⟩ := output_iff.mp f
  obtain ⟨s,w⟩ := output_iff.mp g
  apply byContradiction
  intro k
  apply h (cp v s)
  simp only [CatFailure,lo_cp,hi_cp]
  exact ⟨V,S,u,w,m,k⟩

theorem mixed_iff (A B G R : Real M) : Mixed A B G R ↔ ∀ e, ¬MixFailure e A B G R := by
  constructor
  · rintro h e ⟨Z,V,S,z,b,f,g,m,q,t⟩
    exact t (h Z (output_iff.mpr ⟨_,z⟩) b V S (output_iff.mpr ⟨_,f⟩)
      (output_iff.mpr ⟨_,g⟩) m (output_iff.mpr ⟨_,q⟩))
  intro h Z c b V S f g m p
  obtain ⟨a,z⟩ := output_iff.mp c
  obtain ⟨v,u⟩ := output_iff.mp f
  obtain ⟨s,w⟩ := output_iff.mp g
  obtain ⟨r,q⟩ := output_iff.mp p
  apply byContradiction
  intro k
  apply h (cp a (cp v (cp s r)))
  simp only [MixFailure,lo_cp,hi_cp]
  exact ⟨Z,V,S,z,b,u,w,m,q,k⟩

theorem catFailureD (i : Num C I) (a : RV C x) (b : RV C y) (g : RV C z) :
    D C (fun t => CatFailure (I t) (x t) (y t) (z t)) := by
  apply D.exR; apply D.exR
  let v := (RV.view (V.last C)).up
  let s := RV.view (V.last C.up)
  let u := (b.join g).up.up
  exact (outputD i.up.up.lo u v).and ((outputD i.up.up.hi u s).and
    ((mlD (a.up.up.join v) s).and (D.TLe (v.join s) b.up.up).neg))

theorem mixFailureD (i : Num C I) (a : RV C x) (b : RV C y) (g : RV C z) (u : RV C r) :
    D C (fun t => MixFailure (I t) (x t) (y t) (z t) (r t)) := by
  apply D.exR; apply D.exR; apply D.exR
  let t := (RV.view (V.last C)).up.up
  let v := (RV.view (V.last C.up)).up
  let s := RV.view (V.last C.up.up)
  let f := (b.join g).up.up.up
  let h := f.join u.up.up.up
  let w := a.up.up.up.join v
  let e := i.up.up.up
  apply D.and (outputD e.lo f t)
  apply D.and (D.TLe t b.up.up.up).neg
  apply D.and (outputD e.hi.lo h v)
  apply D.and (outputD e.hi.hi.lo h s)
  exact (mlD w s).and ((outputD e.hi.hi.hi (w.join s) t).and (D.TLe t w).neg)

end CohenWords.Internal
