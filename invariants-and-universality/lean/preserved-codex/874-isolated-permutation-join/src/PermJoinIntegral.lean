import PermJoinOuter
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
open IU16410 Classical
noncomputable section
universe u
namespace IU874.PermJoin
variable {M : Sets.{u}} (z : ZF M)
variable {C I J a b G H U K L δ F Q X Y P W R S Z E d f : M.obj}
variable {x y g h q r w o p t : M.obj}

variable {bL T A V₀ Z' N : M.obj}

/-- The ordered input real samples x. This is the witness in the original Sample. -/
def Draw (M : Sets.{u}) (C d I a u x : M.obj) :=
  tuple M C I x ∧ ∀ i, M.mem i I → ∃ w,
    join M C d (M.app a i) (M.app u i) w ∧ M.mem w (M.app x i)

/-- A single fixed old representative r, followed by the fresh marked blocks.
The conditions use the original all-real completion on each row space. -/
def Fresh (M : Sets.{u}) (C d I J a b U K L δ A r : M.obj) :=
  AE M C I fun u => ∃ x y o, Draw M C d I a u x ∧
    M.mem o A ∧ M.mem y o ∧ Together M C b U K L δ x r y ∧ tuple M C J y

def Iterated (M : Sets.{u}) (C d I J a b bL U K L δ A : M.obj) :=
  AE M C L fun v => ∃ r, Draw M C d L bL v r ∧ Fresh M C d I J a b U K L δ A r

include z
theorem row_integral (hc : maps M M.omega M.two C) (dd : doubling M d)
    (ml : MachineLaws M C d) (cr : CodesRed M C Z')
    (hi : KF M I) (hj : KF M J)
    (ag : action M C I a G) (ah : action M C J b H)
    (dg : Diagram M I J G H U K L δ)
    (hx : law M C d I a G X P) (hq : Quotient M C L F Q) (hy : Quotient M C J H Y)
    (ht : product M Q X T) (hf : M.Map f T Y)
    (desc : Descends M C J b U K L δ Q X f)
    (sa : M.sub A Y) (m : M.mem q Q) (n : M.mem r q) :
    Large M X P (fun p => M.mem (M.app f (M.ordered q p)) A) ↔
      Fresh M C d I J a b U K L δ A r := by
  obtain ⟨B,_,u⟩ := z.preimage hf A
  obtain ⟨E,se,e⟩ := z.fiber X B q
  have ep (p) (t : M.mem p X) := (e _ t).trans (u _ ((ht _).mpr ⟨q,p,m,t,rfl⟩))
  refine (z.large_iff hx.2.1 se _ ep).symm.trans (((ZF.law_iff.mp hx).2.2 E se).trans ?_)
  have rt := orbit_tuple hq m n
  constructor
  · intro h
    apply ZF.ae_mono h
    rintro v _ ⟨p,w,x,px,draw⟩
    have t := se p w
    have xt := orbit_tuple hx.1 t px
    obtain ⟨y,yt,k⟩ := assemble z hc dd ml cr hi ah.1 dg xt rt
    exact ⟨x,y,_,⟨xt,draw⟩,(ep _ t).mp w,desc _ m _ t _ px _ n _ yt k,k,yt⟩
  · intro h
    apply ZF.ae_mono h
    rintro v _ ⟨x,y,o,⟨xt,draw⟩,ao,oy,k,yt⟩
    obtain ⟨p,p'⟩ := z.orbit_exists ag xt
    have t := (hx.1 p).mpr ⟨x,xt,p'⟩
    have px := ZF.orbit_self ag xt p'
    have w := desc _ m _ t _ px _ n _ yt k
    have a' := (hf.2 _ ((ht _).mpr ⟨q,p,m,t,rfl⟩)).1
    have c₁ := centered z hj ah hy a' w
    have c₂ := centered z hj ah hy (sa _ ao) oy
    have q' := z.ext _ _ (fun y' => (c₁ y').trans (c₂ y').symm)
    exact ⟨p,(ep _ t).mpr (q'.symm ▸ ao),x,px,draw⟩

theorem iterated_integral (hc : maps M M.omega M.two C) (dd : doubling M d)
    (ml : MachineLaws M C d) (cr : CodesRed M C Z')
    (hi : KF M I) (hj : KF M J)
    (ag : action M C I a G) (ah : action M C J b H)
    (dg : Diagram M I J G H U K L δ) (ind : Induced M H K L F)
    (hx : law M C d I a G X P) (hq : law M C d L bL F Q R) (hy : Quotient M C J H Y)
    (ht : product M Q X T) (hf : M.Map f T Y)
    (desc : Descends M C J b U K L δ Q X f) (sa : M.sub A Y) :
    Large M Q R (fun q => Large M X P (fun p => M.mem (M.app f (M.ordered q p)) A)) ↔
      Iterated M C d I J a b bL U K L δ A := by
  obtain ⟨_,_,_,af⟩ := z.induced_action ah dg.marked dg.rest ind
  obtain ⟨B,_,u⟩ := z.preimage hf A
  obtain ⟨E,se,e⟩ := z.rows Q X P B
  have eq (q) (m : M.mem q Q) : M.mem q E ↔
      Large M X P (fun p => M.mem (M.app f (M.ordered q p)) A) :=
    (e q m).trans (ZF.large_congr fun p n => u _ ((ht _).mpr ⟨q,p,m,n,rfl⟩))
  refine (z.large_iff hq.2.1 se _ eq).symm.trans (((ZF.law_iff.mp hq).2.2 E se).trans ?_)
  constructor
  · intro h
    apply ZF.ae_mono h
    rintro v _ ⟨q,w,r,n,s⟩
    have m := se _ w
    exact ⟨r,⟨orbit_tuple hq.1 m n,s⟩,(row_integral z hc dd ml cr hi hj ag ah dg hx
      hq.1 hy ht hf desc sa m n).mp ((eq q m).mp w)⟩
  · intro h
    apply ZF.ae_mono h
    rintro v _ ⟨r,⟨rt,s⟩,g'⟩
    obtain ⟨q,v'⟩ := z.orbit_exists af rt
    have m := (hq.1 _).mpr ⟨r,rt,v'⟩
    have n := ZF.orbit_self af rt v'
    exact ⟨q,(eq _ m).mpr ((row_integral z hc dd ml cr hi hj ag ah dg hx
      hq.1 hy ht hf desc sa m n).mpr g'),r,n,s⟩
end IU874.PermJoin
