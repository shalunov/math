import B2MoveGenerate
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

variable {R : V.obj → V.obj → Prop} {n : Nat}

theorem fixedAt.square (a : fixedAt V B R n α) (h : ordinalSquare V α X Y) :
    fixedAt V B R (n+1) X := by
  have xc := (sharp_marked_square_order (Par := B) h).1
  refine fixedAt.add (s := V.env α) (d := sharpFProduct 1 1 0) ⟨xc,?_⟩ (fun _ => a)
  intro W wc
  refine (sharp_sat_product _ _ _ _ (sharp_marked_push_in (fun _ => a.1) wc)).trans ?_
  change V.Product α α W ↔ W = X
  exact ⟨fun e => V.laws.ext _ _ (fun i => (e i).trans (h.2.1 i).symm),fun e => e.symm ▸ h.2.1⟩

theorem fixedAt.squareEdges (a : fixedAt V B R n α) (h : ordinalSquare V α X Y) :
    fixedAt V B R (n+2) Y := by
  have xc := a.square h
  have rc := (sharp_marked_square_order (Par := B) h).2
  let w := push X (V.env α)
  have wc (i : Nat) : fixedAt V B R (n+1) (w i) := by
    cases i with | zero => exact xc | succ i => exact a.grow (Nat.le_succ n)
  refine fixedAt.collect (d := sharpBSquarePair.compile) rc wc ?_
  intro z zc
  rw [sharp_sat_bounded _ _ (sharp_marked_push_in (fun i => (wc i).1) zc),sharp_bsquare_pair_sat]
  constructor
  · intro e
    obtain ⟨x,y,hx,hy,rfl⟩ := h.2.2.1 _ e
    obtain ⟨a,b,aa,ba,rfl⟩ := (h.2.1 _).mp hx
    obtain ⟨i,j,ia,ja,rfl⟩ := (h.2.1 _).mp hy
    exact ⟨_,_,hx,hy,rfl,_,_,_,_,aa,ba,ia,ja,rfl,rfl,(pair_lt h aa ba ia ja).mp e⟩
  rintro ⟨x,y,_,_,rfl,a,b,i,j,aa,ba,ia,ja,rfl,rfl,z⟩
  exact (pair_lt h aa ba ia ja).mpr z

theorem fixedAt.inverse (a : fixedAt V B R n α) (b : fixedAt V B R n β)
    (h : Tape V α X Y β f) (p : sharpAddressPrefix V X Y β k) :
    fixedAt V B R (n+3) k := by
  have g := sharp_marked_address_inverse_in (Par := B) h p
  let w := push Y (push β (V.env X))
  have wc (i : Nat) : fixedAt V B R (n+2) (w i) := by
    rcases i with _|_|i
    · exact a.squareEdges h.square
    · exact b.grow (by omega)
    exact (a.square h.square).grow (by omega)
  refine fixedAt.add (d := (sharpBAddressPrefix 0 1 2 3).compile) ⟨g,?_⟩ wc
  intro Z c
  rw [sharp_sat_bounded _ _ (sharp_marked_push_in (fun i => (wc i).1) c),sharp_baddress_prefix_sat]
  change sharpAddressPrefix V X Y β Z ↔ Z = k
  exact ⟨fun t => sharp_address_prefix_unique h.square t p,fun e => e.symm ▸ p⟩

end IU13B2.Dyadic.InternalTree.Loom
