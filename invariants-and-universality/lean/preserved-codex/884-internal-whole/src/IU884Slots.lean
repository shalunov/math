import IU884Model
import J821Slices
import J821Readout

namespace InvariantsUniversality.Internal884.Bind
open ZF IU823FO IU821FO
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxHeartbeats 2000000

theorem agree_bits {a b : Bitstream M} {n : Index M} :
    IU821FO.Agree a b n ↔ Internal884.Agree n.v a.v b.v := by
  constructor
  · intro h x hx
    let i : Index M := ⟨x,nat_sub _ n.ok _ hx⟩
    exact (bit_one (a:=a) (i:=i)).symm.trans ((iff_of_eq (congrArg (· = 1) (h i hx))).trans bit_one)
  · intro h i hi
    have k : (model M).mem i.v a.v ↔ (model M).mem i.v b.v := h _ hi
    unfold bit
    split <;> split <;> first | rfl | tauto

theorem cyl_inj {a b : Bitstream M} {n : Index M} (s : Sub a.v n.v) (t : Sub b.v n.v)
    (e : IU821FO.Cyl a n = IU821FO.Cyl b n) : a.v = b.v := by
  have h := agree_bits.mp (agreeCyl (a:=a) (b:=b) (n:=n) (by rw [e]; exact own _ _))
  exact ZF.ext fun x => ⟨fun u => (h x (s x u)).mp u,fun u => (h x (t x u)).mpr u⟩

theorem level_bits {n w : Index M} (h : Level n w) :
    ∃ b : Bitstream M, Sub b.v n.v ∧ w = IU821FO.Cyl b n := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨r,l⟩ := Internal884.cut a.v n.v
  have s : Sub r n.v := fun i hi => ((l i).mp hi).2
  let b : Bitstream M := ⟨r,sub_trans s (nat_sub _ n.ok)⟩
  exact ⟨b,s,cyl_eq (agree_bits.mpr (fun i hi => ((l i).trans (and_iff_left hi)).symm))⟩

noncomputable def marker (i : Index M) := view (model M) (pair i.v i.v)

theorem mark_mem (i : Index M) (x : M) : x ∈ₘ (marker i).v ↔ x = i.v := by
  have k : Tape (pair i.v i.v) := by
    intro z hz
    rcases pair_spec.mp hz with rfl|rfl <;> exact i.ok
  unfold marker
  rw [view_eq (M:=model M) ⟨_,k⟩]
  exact pair_spec.trans (iff_of_eq (or_self _))

theorem marker_unique {i k j : Index M} (u : i < j) (v : k < j)
    (e : IU821FO.Cyl (marker i) j = IU821FO.Cyl (marker k) j) : i.v = k.v := by
  have b {x : Index M} (t : x < j) : Sub (marker x).v j.v := by
    intro z h
    rw [(mark_mem _ _).mp h]
    exact t
  have a := cyl_inj (b u) (b v) e
  exact (mark_mem k i.v).mp (a ▸ (mark_mem i i.v).mpr rfl)

theorem slot_graph (e : M) (j n : Index M) (L : M) :
    ∃ f : M, ∀ z, z ∈ₘ f ↔ z ∈ₘ prod (prod j.v L) (power n.v) ∧
      ∃ i : Index M, ∃ a b : Bitstream M, z = op (op i.v a.v) b.v ∧
        val (model M) e (cp (IU821FO.Cyl a n) (IU821FO.Cyl (marker i) j)) = IU821FO.Cyl b n := by
  apply IU823FO.sep (M:=model M) (prod (prod j.v L) (power n.v))
    (p:=fun z => ∃ i : Index M, ∃ a b : Bitstream M,
      z = (model M).ordered ((model M).ordered i.v a.v) b.v ∧
      val (model M) e (cp (IU821FO.Cyl a n) (IU821FO.Cyl (marker i) j)) = IU821FO.Cyl b n)
  unfold marker
  jl

theorem slots {B : Bitstream M} (s : Small B) (j n : Index M) {L : M}
    (l : Sub L (power n.v))
    (hit : ∀ a : Bitstream M, a.v ∈ₘ L → stage B j n a) :
    WeightLE n.v L (num 1) j.v := by
  obtain ⟨e,d,u⟩ := s j n
  obtain ⟨f,h⟩ := slot_graph e j n L
  have slot (i : Index M) (a : Bitstream M) (ha : a.v ∈ₘ L) :
      Slot B j n (cp (IU821FO.Cyl a n) (IU821FO.Cyl (marker i) j)) :=
    ⟨_,_,rfl,⟨a,rfl,hit a ha⟩,⟨marker i,rfl⟩⟩
  have emb : Embeds (prod j.v L) (power n.v) := by
    refine ⟨f,⟨?_,?_,?_⟩,?_⟩
    · intro z hz
      obtain ⟨p,q,hp,hq,rfl⟩ := prod_elim ((h _).mp hz).1
      exact ⟨p,q,hp,hq,op_spec.mpr rfl⟩
    · intro p hp
      obtain ⟨i,a,hi,ha,rfl⟩ := prod_elim hp
      let x : Bitstream M := ⟨a,sub_trans (power_spec.mp (l _ ha)) (nat_sub _ n.ok)⟩
      let k : Index M := ⟨i,nat_sub _ j.ok _ hi⟩
      obtain ⟨b,t,y⟩ := level_bits (d _ (slot k x ha))
      exact ⟨_,edge_iff.mpr ((h _).mpr ⟨op_mem.mpr ⟨op_mem.mpr ⟨hi,ha⟩,power_spec.mpr t⟩,
        k,x,b,rfl,y⟩)⟩
    · intro p x y ex ey
      obtain ⟨hx,i,a,b,g,k⟩ := (h _).mp (edge_iff.mp ex)
      obtain ⟨hy,i',a',b',g',k'⟩ := (h _).mp (edge_iff.mp ey)
      obtain ⟨rfl,rfl⟩ := op_inj g
      obtain ⟨v,rfl⟩ := op_inj g'
      obtain ⟨w,t⟩ := op_inj v
      obtain rfl := N.ext w
      obtain rfl := IU823FO.Real.ext t
      exact cyl_inj (power_spec.mp (op_mem.mp hx).2) (power_spec.mp (op_mem.mp hy).2)
        (k.symm.trans k')
    · intro x y z ex ey
      obtain ⟨hx,i,a,b,g,k⟩ := (h _).mp (edge_iff.mp ex)
      obtain ⟨hy,i',a',b',g',k'⟩ := (h _).mp (edge_iff.mp ey)
      obtain ⟨rfl,rfl⟩ := op_inj g
      obtain ⟨rfl,t⟩ := op_inj g'
      obtain rfl := IU823FO.Real.ext t
      obtain ⟨hi,ha⟩ := op_mem.mp (op_mem.mp hx).1
      obtain ⟨hi',ha'⟩ := op_mem.mp (op_mem.mp hy).1
      obtain ⟨r,v⟩ := cp_inj (u _ _ (slot i a ha) (slot i' a' ha') (k.trans k'.symm))
      exact congrArg₂ op (marker_unique (j:=j) hi hi' v)
        (cyl_inj (power_spec.mp (l _ ha)) (power_spec.mp (l _ ha')) r)
  exact emb.trans (product_row _ _ ∅ₘ (successor_mem _))

end InvariantsUniversality.Internal884.Bind
