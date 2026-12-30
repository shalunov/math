import B2SameWorld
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

variable {I J : V.obj → Prop}

theorem classElementary.witnessIn (e : classElementary V.mem I J)
    (m : ∀ i, I (s i)) (d : Formula) (a : J x)
    (w : sharpClassSat V.mem J (push x s) d) :
    ∃ y, I y ∧ sharpClassSat V.mem J (push y s) d := by
  have b := (e.2 _ m (sharpFEx d)).mpr ((sharp_sat_exist_class _ _ _ _).mpr ⟨x,a,w⟩)
  obtain ⟨y,q,z⟩ := (sharp_sat_exist_class _ _ _ _).mp b
  exact ⟨y,q,(e.2 _ (inner_push m q) d).mp z⟩

theorem markedStep.cutClosure {R₀ : V.obj → V.obj → Prop}
    (e : classElementary V.mem I (sharpLiteralConstructible V B))
    (a : ∀ x y, R₀ x y → I x) {n : Nat} (p : markedStep V B R₀ n x y) : I x := by
  induction n generalizing x y with
  | zero => exact a _ _ p
  | succ n ih =>
    obtain ⟨s,t,d,r,h,_⟩ := p
    obtain ⟨z,i,q⟩ := e.witnessIn (s := s) (fun j => ih (r j)) d h.1 ((h.2 _ h.1).mpr rfl)
    exact ((h.2 z (e.1 _ i)).mp q) ▸ i

theorem marked_in_cut (r : Marked V α X Y β f B T u x)
    (e : imageCut V (sharpLiteralConstructible V B) (fun z => z = B) k U)
    (ok : V.Ordinal k) (a : V.mem α k) (b : V.mem β k) : V.sub T U := by
  intro j l
  let R₀ (x _ : V.obj) := V.mem x U
  have ac := (e.2.2.1 _ r.addresses.square.1).mpr a
  have bc := (e.2.2.1 _ r.addresses.ord).mpr b
  have t := tape_parameter_fixed (R := R₀) r ac bc (e.2.1 _ rfl)
    (fun _ i => (e.2.2.1 _ (ord_mem r.addresses.square.1 i)).mpr (ok.1 _ a _ i)) l
  exact t.2.cutClosure (I := fun z => V.mem z U) e.2.2.2 (fun _ _ p => p)

end IU13B2.Dyadic.InternalTree.Loom
