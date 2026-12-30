import B2BlockInside
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}


open IU13B1.Large
variable {κ : V.obj}
variable (h : Inaccessible V κ) (v : levels V κ H)
local notation "W₁" => rankModel h v

theorem upper_pair_fields (x : (W₁).obj) {u z : V.obj} (e : x.val = V.ordered u z) :
    ∃ i j : (W₁).obj, i.val = u ∧ j.val = z ∧ x = (W₁).ordered i j := by
  have t : V.mem (V.ordered u z) (V.app H κ) := e ▸ x.property
  obtain ⟨a,b⟩ := sharp_actual_rank_ordered_components h v t
  exact ⟨⟨u,a⟩,⟨z,b⟩,rfl,rfl,Subtype.ext e⟩

theorem upper_frame_link (P F L : (W₁).obj)
    (s : (W₁).Rel P P L (fun x y => ∃ i j a,
      x = (W₁).ordered i a ∧ y = (W₁).ordered j a ∧ (W₁).atPair F i j)) :
    V.Rel P.val P.val L.val (fun x y => ∃ i j a,
      x = V.ordered i a ∧ y = V.ordered j a ∧ V.atPair F.val i j) := by
  apply sharp_actual_rank_relation h v _ _ _ _ s
  intro x y _ _
  constructor
  · rintro ⟨i,j,a,rfl,rfl,t⟩
    exact ⟨i.val,j.val,a.val,rfl,rfl,t⟩
  rintro ⟨i,j,a,xi,yj,m⟩
  obtain ⟨i',a',rfl,rfl,ex⟩ := upper_pair_fields h v x xi
  obtain ⟨j',b',rfl,w,ey⟩ := upper_pair_fields h v y yj
  obtain rfl := Subtype.ext w
  exact ⟨i',j',b',ex,ey,m⟩

theorem upper_frame_body {U A : (W₁).obj} (s : SharpTruthFrame W₁ U A) (p q : V.obj)
    (x : V.mem p s.D.val) (y : V.mem q s.D.val) :
    V.atPair s.H.val p q ↔ ∃ i j a b t, p = V.ordered i a ∧ q = V.ordered j b ∧
      V.atPair s.Bdy.val i j ∧ V.mem t U.val ∧ sharpAssignmentPush V a b t := by
  let p' : (W₁).obj := ⟨p,sharp_actual_rank_member h v s.D x⟩
  let q' : (W₁).obj := ⟨q,sharp_actual_rank_member h v s.D y⟩
  apply (s.body p' q' x y).trans
  constructor
  · rintro ⟨i,j,a,b,t,pi,qj,k,z,f⟩
    exact ⟨i.val,j.val,a.val,b.val,t.val,congrArg Subtype.val pi,congrArg Subtype.val qj,
      k,z,(sharp_actual_rank_assignment_push h v _ _ _).mp f⟩
  rintro ⟨i,j,a,b,t,pi,qj,k,z,f⟩
  obtain ⟨i',a',rfl,rfl,ex⟩ := upper_pair_fields h v p' pi
  obtain ⟨j',b',rfl,rfl,ey⟩ := upper_pair_fields h v q' qj
  let t' : (W₁).obj := ⟨t,sharp_actual_rank_member h v U z⟩
  exact ⟨i',j',a',b',t',ex,ey,k,z,(sharp_actual_rank_assignment_push h v a' b' t').mpr f⟩

end IU13B2.Dyadic.InternalTree.Loom
