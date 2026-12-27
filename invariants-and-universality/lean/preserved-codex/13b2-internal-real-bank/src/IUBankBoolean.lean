import IUBankSplice

/-! Compare the actual regular-open events inside the ground membership
structure. This conclusion does not quantify over external generics. -/

set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel.Bank13B2
open IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}


variable {P L T D a N i Q U p q : M.obj}

def fullEvent (M : ZFCModel.{u}) (P L N i p : M.obj) :=
  ∀ y, M.mem y P → M.atPair L y p →
    ∃ t, positive M P L N i t ∧ M.atPair L t y

def cutEvent (M : ZFCModel.{u}) (Q L U q : M.obj) :=
  ∀ z, M.mem z Q → M.atPair L z q → ∃ u, M.mem u U ∧ common M Q L z u

theorem event_equiv (it : Iteration M P L T D)
    (ha : M.mem a M.omegaTwo) (cut : Cut M P a Q)
    (ht : thin M P L N i U) (sub : M.sub U Q)
    (hp : M.mem p P) (pr : Prefix M p a q) :
    fullEvent M P L N i p ↔ cutEvent M Q L U q := by
  obtain ⟨qp,_,_,tail⟩ := it.projections.restrict a ha p q hp pr
  have qe := prefix_early pr
  constructor
  · intro h z hz zq
    obtain ⟨zp,ze⟩ := (cut _).mp hz
    obtain ⟨y,yp,yp',yz⟩ := tail _ zp ze zq
    obtain ⟨t,v,ty⟩ := h y yp yp'
    obtain ⟨u,hu,r,rp,ru,rt⟩ := ht.2.2 _ v
    obtain ⟨up,ue⟩ := (cut _).mp (sub _ hu)
    obtain ⟨w,b⟩ := prefix_exists M r a
    obtain ⟨wp,_,weak,_⟩ := it.projections.restrict a ha r w rp b
    have ry := it.transitive _ _ _ rp v.1 yp rt ty
    exact ⟨u,hu,w,(cut _).mpr ⟨wp,prefix_early b⟩,
      weak _ zp ze (it.transitive _ _ _ rp yp zp ry yz),weak _ up ue ru⟩
  · intro h y yp yp'
    obtain ⟨w,b⟩ := prefix_exists M y a
    obtain ⟨wp,_,weak,join⟩ := it.projections.restrict a ha y w yp b
    have pq := (it.projections.restrict a ha p q hp pr).2.1
    have wq := weak _ qp qe (it.transitive _ _ _ yp hp qp yp' pq)
    obtain ⟨u,hu,z,hz,zw,zu⟩ := h w ((cut _).mpr ⟨wp,prefix_early b⟩) wq
    obtain ⟨zp,ze⟩ := (cut _).mp hz
    obtain ⟨t,tp,ty,tz⟩ := join _ zp ze zw
    obtain ⟨up,s,sp,is',us⟩ := ht.1 _ hu
    exact ⟨t,⟨tp,s,sp,is',it.transitive _ _ _ tp up sp
      (it.transitive _ _ _ tp zp up tz zu) us⟩,ty⟩

/-- Both truth sets are produced by the model's own Separation scheme.
The full regular open is exactly the inverse image of the cut regular open
under actual graph restriction. -/
def reflected (M : ZFCModel.{u}) (P L a Q N i U : M.obj) :=
  ∃ R S, (∀ p, M.mem p R ↔ M.mem p P ∧ fullEvent M P L N i p) ∧
    (∀ q, M.mem q S ↔ M.mem q Q ∧ cutEvent M Q L U q) ∧
    ∀ p q, M.mem p P → Prefix M p a q → (M.mem p R ↔ M.mem q S)

theorem reflect_truth (it : Iteration M P L T D)
    (ha : M.mem a M.omegaTwo) (cut : Cut M P a Q)
    (ht : thin M P L N i U) (sub : M.sub U Q) :
    reflected M P L a Q N i U := by
  obtain ⟨R,hR⟩ := M.cut P (push P (push L (push N (M.env i))))
    (fun z => fullEvent M (z 1) (z 2) (z 3) (z 4) (z 0))
    (by unfold fullEvent positive; int16410)
  obtain ⟨S,hS⟩ := M.cut Q (push Q (push L (M.env U)))
    (fun z => cutEvent M (z 1) (z 2) (z 3) (z 0))
    (by unfold cutEvent common; int16410)
  refine ⟨R,S,hR,hS,?_⟩
  intro p q hp pr
  have hq := (cut _).mpr ⟨(it.projections.restrict _ ha _ _ hp pr).1,prefix_early pr⟩
  have h := event_equiv it ha cut ht sub hp pr
  exact ⟨fun v => (hS _).mpr ⟨hq,h.mp ((hR _).mp v).2⟩,
    fun v => (hR _).mpr ⟨hp,h.mpr ((hS _).mp v).2⟩⟩

end IU16410.ZFCModel.Bank13B2
