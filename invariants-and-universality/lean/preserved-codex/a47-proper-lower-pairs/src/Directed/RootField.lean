import Directed.Diagonal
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


open FirstJump.Internal.Estimates
variable {F : Obs M} {I : M.obj}

/-- Positive weight on every random name of the label degree. -/
def rootField (J : Real M → M.obj) (P : Real M) : Obs M :=
  fun X E => ∀ R, Root J P X R → E R

theorem root_coded (g : DegreeMap J) (P : Real M) : Coded (rootField J P) := by
  intro Γ A x b u v
  apply allR
  let r := RV.view (V.last A)
  exact ((mlD (RV.const P) r).and
    ((g.1.graph u.up).eq (V.degree ((RV.const P).join r)))).imp (r.v.mem v.up)

theorem root_same (e : J X = J Y) (P : Real M) : Same (rootField J P X) (rootField J P Y) := by
  intro E _
  unfold rootField Root
  rw [e]

theorem root_stable (s : StableLabel J X) (P : Real M) : StableAt (rootField J P) X :=
  s.mono fun _ h => root_same h P

theorem root_dominated (J : Real M → M.obj) (P X V : Real M) (h : J X = degree V) :
    AC (rootField J P X) (outputLaw (join X V)) := by
  intro E _ u R w
  exact output_atom u (((join_r _ _).trans ((degree_eq _ _).mp (w.2.symm.trans h)).1).trans
    (join_r _ _))

theorem root_present (h : High J P C) (v : TLe C X) :
    ¬ rootField J P X (fun _ => False) := by
  obtain ⟨R,r⟩ := h.root v
  exact fun e => e R r

theorem covers_point (h : ∀ E, Region M E → F X E → E R) (j : N M) :
    CoversAt (fun _ => R) j (F X) := by
  refine ⟨0,0,by rw [zero_stretch]; exact pow_pos _,?_⟩
  intro E d f
  apply ceiling_cap
  intro k
  let W : Real M := ⟨M.empty,fun x m => (M.empty_spec x m).elim⟩
  refine ⟨W,fun _ a => (a (h _ d f)).elim,?_⟩
  intro n
  have t : charge W 0 n = 0 := by
    apply Card.value
    apply Card.zero
    rintro _ ⟨_,_,w,_,m,_⟩
    exact M.empty_spec _ m
  rw [t,zero_stretch]
  exact zle _

theorem root_available (ad : AD M) (g : DegreeMap J) (h : imageLaw J P) (B : Real M) :
    Available J (rootField J P) (fun r _ => r) (fun _ => 1) P B := by
  obtain ⟨k,w⟩ := absorption ad g (h.translated g) B
  intro j _
  apply ((random_ae P).both w).mono
  rintro R ⟨r,p⟩ b
  let T := join b (join k (join P R))
  obtain ⟨X,v⟩ := p T (join_r _ _)
  obtain ⟨I,i⟩ := real_choice (P:=fun _ Y => Y = X) ad
    (fun _ y => Representation.eqD y (RV.const X)) (fun _ => ⟨X,rfl⟩)
  refine ⟨T,join_l _ _,1,I,next _,refl _,fun l _ => by rw [i];exact v,?_⟩
  have a := covers_point (F:=rootField J P) (X:=X) (R:=R) (fun _ _ z => z _ ⟨r,v.2.1⟩) j
  apply a.mono
  intro E _ e
  have t := e 0 (next _)
  rwa [i] at t

end Directed
