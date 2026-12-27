import IU891PhysicalRows

/-! The actual internal translation of the second portion of a word. -/

open IU823FO
open InvariantsUniversality.Internal884
open InvariantsUniversality.Internal884.ZF
open InvariantsUniversality.Internal884.Column
noncomputable section

namespace IU891.Cover

universe u
attribute [local instance] IU891.ReverseZF.structureOf IU891.ReverseZF.zf
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4500

variable {M : Model.{u}} {I a b x y f U V W A D : M.obj}

theorem le_sub {i j : N M} (h : i ≤ j) : Sub i.v j.v := by
  intro x hx
  have hx' : M.mem x M.omega := nat_sub i.v i.ok x hx
  exact tll (a:=⟨x,hx'⟩) hx h

/-- The forward shift on the internal m-element ordinal. -/
def shift (k m : N M) :=
  IU881.graphOn M m.v fun x => (plus k (asN M x)).v

theorem shift_mem (k m : N M) (z : M.obj) :
    M.mem z (shift k m) ↔ ∃ x, M.mem x m.v ∧
      z = M.ordered x (plus k (asN M x)).v := IU881.mem_graph _ (by fd) _

theorem shift_edge (k m : N M) :
    edge (shift k m) x y ↔ M.mem x m.v ∧ y = (plus k (asN M x)).v := by
  rw [edge_mem,shift_mem]
  constructor
  · rintro ⟨i,hi,e⟩
    obtain ⟨rfl,d⟩ := IU823FO.op_inj (M:=M) e
    exact ⟨hi,d⟩
  · rintro ⟨hx,rfl⟩
    exact ⟨_,hx,rfl⟩

theorem shift_inj (k m : N M) : Injection (shift k m) m.v M.omega := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨x,hx,e⟩ := (shift_mem k m z).mp hz
    exact ⟨_,_,hx,(plus k (asN M x)).ok,op_spec.mpr e⟩
  · intro x hx
    exact ⟨_,(shift_edge k m).mpr ⟨hx,rfl⟩⟩
  · intro x y z hy hz
    exact ((shift_edge k m).mp hy).2.trans ((shift_edge k m).mp hz).2.symm
  · intro x y z hx hy
    obtain ⟨u,rfl⟩ := (shift_edge k m).mp hx
    obtain ⟨v,e⟩ := (shift_edge k m).mp hy
    have d := congrArg N.v (IU823FO.cancel (N.ext e))
    rwa [norm_v (x:=x) (nat_sub m.v m.ok x u),norm_v (x:=y) (nat_sub m.v m.ok y v)] at d

theorem shift_image (k m : N M) {R : M.obj} (h : Image (shift k m) m.v R) :
    Rest k.v (plus k m).v R := by
  intro x
  rw [h]
  change (∃ i, M.mem i m.v ∧ edge (shift k m) i x) ↔
    M.mem x (plus k m).v ∧ ¬ M.mem x k.v
  constructor
  · rintro ⟨i,hi,e⟩
    let j : N M := ⟨i,nat_sub m.v m.ok i hi⟩
    have d := ((shift_edge k m).mp e).2
    change x = (plus k (asN M j.v)).v at d
    rw [asN_v] at d
    rw [d]
    exact ⟨strictR k (show j < m from hi),nlt (leP k j)⟩
  · rintro ⟨hx,hu⟩
    let j : N M := ⟨x,nat_sub (plus k m).v (plus k m).ok x hx⟩
    obtain ⟨i,hi,d⟩ := (split_sum k m j hx).resolve_left hu
    exact ⟨i.v,hi,(shift_edge k m).mpr ⟨hi,by rw [asN_v]; exact congrArg N.v d⟩⟩

theorem exchange {X : Type u} [lang.Structure X] [ZF X] (A B : X) :
    Embeds (prod A B) (prod B A) := by
  let flip := fun (p q : X) => ∃ i j, IsOP i j p ∧ IsOP j i q
  have tot (p : X) (hp : p ∈ₘ prod A B) : ∃ q, q ∈ₘ prod B A ∧ flip p q := by
    obtain ⟨i,j,hi,hj,rfl⟩ := prod_elim hp
    exact ⟨_,op_mem.mpr ⟨hj,hi⟩,i,j,op_spec.mpr rfl,op_spec.mpr rfl⟩
  have uniq (p q r : X) (u : flip p q) (v : flip p r) : q = r := by
    obtain ⟨i,j,h,k⟩ := u
    obtain ⟨a,b,g,l⟩ := v
    obtain ⟨rfl,rfl⟩ := InvariantsUniversality.Internal884.op_inj ((op_spec.mp h).symm.trans (op_spec.mp g))
    exact (op_spec.mp k).trans (op_spec.mp l).symm
  obtain ⟨g,mg,e⟩ := graph_of flip (by iu884_formula) tot (fun i _ => uniq i)
  refine ⟨g,mg,?_⟩
  intro p q r u v
  obtain ⟨i,j,h,k⟩ := ((e p r).mp u).2
  obtain ⟨a,b,y,z⟩ := ((e q r).mp v).2
  exact uniq r p q ⟨j,i,k,h⟩ ⟨b,a,z,y⟩

theorem word_split (k m : N M) :
    Embeds (M.power (plus k m).v) (prod (M.power k.v) (M.power m.v)) := by
  have s := shift_inj k m
  obtain ⟨R,_,im⟩ := s.image (sub_self _)
  obtain ⟨_,p,_⟩ := s.patterns (sub_self _) im
  obtain ⟨_,b,_⟩ := word_product (le_sub (leP k m)) (shift_image k m im)
  exact b.emb_rev.trans ((self_emb _).mul p.emb_rev)

/-- Cancel the full k-bit factor. Its power set is inhabited even at zero. -/
theorem shorten (k m : N M) (d : Sub D (M.power (plus k m).v))
    (w : Embeds (prod (M.power k.v) D) (M.power (plus k m).v)) :
    Embeds D (M.power m.v) := by
  have kd := k_subset (k_nat (plus k m).v (plus k m).ok).power d
  have kk := (k_nat k.v k.ok).power
  refine cancel_right kd kk ⟨∅ₘ,power_spec.mpr (empty_sub _)⟩ ?_
  exact (exchange _ _).trans (w.trans ((word_split k m).trans (exchange _ _)))

end IU891.Cover
