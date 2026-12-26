import IU892ExactCylinder
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 820000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S)
open IU821FO (Cyl)
universe u
variable {X : Type u} [L.Structure X] {w mu c k d f x y a b l : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

theorem relOpen_of_basis (Z : ZF X) (dc : Sub d c) (bd : Sub b d)
    (loc : ∀ x, x ∈ₘ b → ∃ t, Word t w ∧ Sub t x ∧ ∀ z, z ∈ₘ d → Sub t z → z ∈ₘ b) :
    RelOpen b d c w := by
  obtain ⟨u,r⟩ := Z.cut c (fun v => ∃ t, Word t (v (param w)) ∧ Sub t (v arg) ∧
    ∀ z, z ∈ₘ v (param d) → Sub t z → z ∈ₘ v (param b))
    (by apply D.ex; apply D.conj; apply D.Word; apply D.conj; apply D.sub
        apply D.all; apply D.imp; apply D.atom; apply D.imp; apply D.sub; apply D.atom)
  refine ⟨u,⟨fun _ t => ((r _).mp t).1,?_⟩,?_⟩
  · intro z zu
    obtain ⟨_,t,h,s,q⟩ := (r z).mp zu
    exact ⟨t,h,s,fun y yc ty => (r y).mpr ⟨yc,t,h,ty,q⟩⟩
  intro z
  refine ⟨fun h => ⟨bd z h,(r z).mpr ⟨dc _ (bd z h),loc z h⟩⟩,fun h => ?_⟩
  obtain ⟨_,_,_,s,q⟩ := (r z).mp h.2
  exact q _ h.1 s

include hc hm in
theorem distribution_continuous (ck : Closed k c w) (H : Distribution Z hw mu c k d f) :
    ContinuousOn f d c w := by
  intro a b op p
  apply relOpen_of_basis Z (BM.sub_trans H.domain ck.1) (p.sub H.graph.1)
  intro x xb
  obtain ⟨y,g,ya⟩ := (p x).mp xb
  obtain ⟨s,⟨b',n,hb',nw,ms⟩,sy,o⟩ := op.2 _ ya
  obtain ⟨u,hu,pow⟩ := id hc
  obtain rfl := BaireCat.same_binary Z hu hb'
  let i : N B := ⟨n,nw⟩
  obtain ⟨v,_,e⟩ := cylinder_word Z hw hu pow i ms
  obtain ⟨t,wt,tx,L⟩ := digit_local Z hw hc hm ck H g i
  refine ⟨t,wt,tx,fun z zd tz => ?_⟩
  obtain ⟨r,h⟩ := H.graph.total zd
  have rc := H.graph.range h
  exact (p z).mpr ⟨r,h,o r rc ((e r rc).mpr ((L z r h tz).trans ((e y (op.1 _ ya)).mp sy)))⟩

def Part (f d b : X) (n : N B) (P : N B → Prop) :=
  Sub b d ∧ ∀ x y, Get f x y → (x ∈ₘ b ↔ P (Cyl (bits Z hw y) n))

include hc hm in
theorem part_borel (ck : Closed k c w) (H : Distribution Z hw mu c k d f)
    {n : N B} {P : N B → Prop} (h : Part Z hw f d b n P) : BorelSet b c w := by
  have r : RelOpen b d c w := by
    refine relOpen_of_basis Z (BM.sub_trans H.domain ck.1) h.1 ?_
    intro x xb
    obtain ⟨y,g⟩ := H.graph.total (h.1 x xb)
    obtain ⟨s,ws,sx,t⟩ := digit_local Z hw hc hm ck H g n
    refine ⟨s,ws,sx,fun z zd sz => ?_⟩
    obtain ⟨v,e⟩ := H.graph.total zd
    apply (h.2 _ _ e).mpr
    rw [t z v e sz]
    exact (h.2 _ _ g).mp xb
  obtain ⟨u,o,cap⟩ := r
  exact cap.borel Z (H.gd.borel Z hw hc) (open_borel Z hw hc o)

#print axioms distribution_continuous
#print axioms part_borel
end IU892Transfer
