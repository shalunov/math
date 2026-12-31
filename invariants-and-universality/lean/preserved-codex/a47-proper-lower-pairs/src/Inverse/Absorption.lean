import Inverse.Uniform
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

variable {F J L : Real M → M.obj} {H : M.obj}

/-- The equivalent cone-image form of the translated law at the start
of A.4.7. Every cone image contains [p ⊕ r] almost everywhere. -/
def translated (F : Real M → M.obj) (p : Real M) :=
  ∀ b, AE (fun r => ∃ y, TLe b y ∧ F y = degree (join p r))

def doubleBound (L : Real M → M.obj) :=
  OnCone (fun x => ∃ y, L x = degree y ∧ TLe (jump (jump x)) y)

def composed (M : Model.{u}) (H : M.obj) (L : Real M → M.obj) :=
  fun x => IU823FO.read M H (L x)

theorem composed_degree (f : MapsDegrees M H) (g : DegreeMap L) :
    DegreeMap (composed M H L) := by
  refine ⟨?_,?_,fun x y e => congrArg (IU823FO.read M H) (g.2.2 x y e)⟩
  · obtain ⟨s,b⟩ := replace (M.power M.omega)
      ((V.root M).ord ((V.const H).rd (g.1.graph (RV.view (V.root M)))))
    refine ⟨s,fun z => (b _).trans ⟨?_,?_⟩⟩
    · rintro ⟨x,l,rfl⟩
      let r : Real M := ⟨x,(M.power_spec _ _).mp l⟩
      exact ⟨r,by change M.ordered r.v (composed M H L (view M r.v)) = _; rw [view_eq]⟩
    rintro ⟨r,rfl⟩
    exact ⟨r.v,(M.power_spec _ _).mpr r.sub,by rw [view_eq]; rfl⟩
  intro x
  obtain ⟨y,b⟩ := g.2.1 x
  unfold composed
  rw [b]
  exact (pull_degree f).2.1 y

theorem translated_comp (ad : AD M) (g : DegreeMap L)
    (v : doubleBound L) (h : translated (pull M H) P) :
    translated (composed M H L) P := by
  obtain ⟨t,a⟩ := v
  intro b
  let D := fun y => ∃ x, TLe b x ∧ L x = degree y
  have s : Region M D := by
    intro Γ A y q
    apply IU823FO.D.exR
    let x := RV.view (V.last A)
    exact (IU823FO.D.TLe (RV.const b) x).and ((g.1.graph x).eq (V.degree q.up))
  have m : OnCone D := by
    apply cone_of_cofinal ad D s
    · rintro _ _ e ⟨x,u,z⟩
      exact ⟨x,u,z.trans e⟩
    intro r
    let x := join t (join b r)
    obtain ⟨y,w,z⟩ := a x (join_l _ _)
    exact ⟨y,((join_r _ _).trans (join_r _ _)).trans
      ((le_jump x).trans ((le_jump _).trans z)),x,(join_l _ _).trans (join_r _ _),w⟩
  obtain ⟨k,u⟩ := m
  apply (h k).mono
  rintro r ⟨y,w,d⟩
  obtain ⟨x,q,z⟩ := u y w
  exact ⟨x,q,by unfold composed; rw [z]; exact d⟩

/-- The exact fiber, using the actual label as a degree name. -/
def inFiber (J : Real M → M.obj) (B D₀ H₀ Y : Real M) :=
  TLe B Y ∧ J Y = degree D₀ ∧ degree (join Y D₀) = degree H₀

def hit (J : Real M → M.obj) (B P R T : Real M) :=
  ∃ Y, inFiber J B (join P R) T Y

theorem hitD (g : DegreeMap J) (B P : Real M) : BiRegion M (hit J B P) := by
  intro Γ A r t v q
  apply D.exR
  let y := RV.view (V.last A)
  let d := (RV.const P).join v.up
  exact (D.TLe (RV.const B) y).and (((g.1.graph y).eq (V.degree d)).and
    ((V.degree (y.join d)).eq (V.degree q.up)))

theorem hit_closed (J : Real M → M.obj) (B P : Real M) : degreeClosed (hit J B P) := by
  rintro r x y e ⟨t,u,v,z⟩
  exact ⟨t,u,v,z.trans e⟩

/-- The bound k precedes the conull set and all names of upper degrees. -/
theorem absorption (ad : AD M) (g : DegreeMap J) (h : translated J P) (B : Real M) :
    ∃ k, AE (fun r => ∀ T, TLe (join k (join P r)) T →
      ∃ Y, inFiber J B (join P r) T Y) := by
  have a (b : Real M) : AE (fun r => ∃ T, TLe (join b r) T ∧ hit J B P r T) := by
    apply (h (join b B)).mono
    rintro r ⟨y,q,t⟩
    exact ⟨join y (join P r),join_le (((join_l b B).trans q).trans (join_l _ _))
      ((join_r _ _).trans (join_r _ _)),y,(join_r b B).trans q,t,rfl⟩
  obtain ⟨k,b⟩ := uniformUpper ad (hitD g B P) (hit_closed J B P) a
  exact ⟨k,b.mono fun _ w T u => w _ ((join_le (join_l _ _)
    ((join_r _ _).trans (join_r _ _))).trans u)⟩

theorem printed_absorption (ad : AD M) (f : MapsDegrees M H) (g : DegreeMap L)
    (v : doubleBound L) (h : translated (pull M H) P) (B : Real M) :
    ∃ k, AE (fun r => ∀ T, TLe (join k (join P r)) T →
      ∃ Y, inFiber (composed M H L) B (join P r) T Y) :=
  absorption ad (composed_degree f g) (translated_comp ad g v h) B

end Inverse
