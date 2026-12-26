import IU844BorelIso
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
attribute [local instance] donorStructure
variable {z o w c b C Y q f g m x y a t d h j n i s v p D X E U F K r A T B V k ρ τ ε : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3800000

namespace Bridge
variable (Lk : Bridge z w)
include Lk

theorem compact (iso : CantorIso w C c f g) (ck : IU842.compact w C K)
    (pre : Preimage g K X) : Compact w c X := by
  have cov := (Lk.donor.compact_iff_finiteCover iso.power).1 ck
  refine ⟨fun x h => iso.enc.1.domain ((pre x).1 h).choose_spec.2,?_⟩
  intro U op cover
  have tot : ∀ A, A ∈ᵐ U → ∃! B, Preimage f A B := by
    intro A _
    obtain ⟨B,p⟩ := Lk.zf.preimage iso.dec.1 A
    exact ⟨B,p,fun _ h => h.unique p Lk.zf⟩
  obtain ⟨V,hv⟩ := Lk.zf.collect _ U (Internal₂.diag (R := Preimage f) (FO.preimage f)) tot
  have ov : ∀ B, B ∈ᵐ V → IU842.opens w C B := by
    intro B bv
    obtain ⟨A,au,h⟩ := (hv B).1 bv
    exact iso.decOpen (op A au) h
  have cv : IU842.covers V K := by
    intro x xk
    obtain ⟨y,xy⟩ := iso.dec.1.total (ck.1 x xk)
    obtain ⟨A,au,ya⟩ := cover y ((pre y).2 ⟨x,xk,(iso.inv x y).1 xy⟩)
    obtain ⟨B,p⟩ := Lk.zf.preimage iso.dec.1 A
    exact ⟨B,(hv B).2 ⟨A,au,p⟩,(p x).2 ⟨y,ya,xy⟩⟩
  obtain ⟨n,t,nw,ft,ht⟩ := cov.2 V ov cv
  have mt : Maps t n V := fromFn ft (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  let R := fun i A => A ∈ᵐ U ∧ ∃ B, App t i B ∧ Preimage f A B
  have dr : Internal₂ R := by
    intro α i a hi ha
    unfold R
    repeat' first | apply FO.preimage | in_step
  obtain ⟨h,gh,rep⟩ := Lk.zf.finiteChoice Lk.hw nw dr (by
    intro i hin
    obtain ⟨B,ib⟩ := mt.1.total hin
    obtain ⟨A,au,p⟩ := (hv B).1 (mt.2 _ _ hin ib)
    exact ⟨A,au,B,ib,p⟩)
  have mh : Maps h n U := ⟨gh,fun i A _ p => (rep i A p).1⟩
  obtain ⟨F,im⟩ := Lk.zf.image mh n
  obtain ⟨i,iw,e⟩ := Lk.finiteImage nw mh im
  refine ⟨F,i,Image.subset mh im,iw,e,?_⟩
  intro y yx
  obtain ⟨x,xk,yx'⟩ := (pre y).1 yx
  obtain ⟨j,B,jn,jb,xb⟩ := ht x xk
  obtain ⟨A,ja⟩ := gh.total jn
  obtain ⟨_,T,jt,p⟩ := rep j A ja
  obtain rfl := mt.1.unique jt jb
  exact ⟨A,(im A).2 ⟨j,jn,ja⟩,(p.iff_of_app iso.dec ((iso.inv _ _).2 yx')).1 xb⟩

end Bridge

end IU844
