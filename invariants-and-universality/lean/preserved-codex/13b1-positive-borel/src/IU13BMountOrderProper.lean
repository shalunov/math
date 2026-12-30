import IU13BMountOrderRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

namespace Capacity
open Calculus
variable {b c f h k m v' a' s' t' i' j' : M.obj}

theorem Narrow.proper (n : Narrow M P ρ V μ) (p : Local M P)
    (v : Limit M P ρ) (rp : M.mem ρ P) (wr : M.mem M.omega ρ)
    (h : BoundedRead M V μ G B) (r : M.Rel V ρ I (Seen M P μ)) (ip : M.mem I P)
    (xv : M.mem x V) (done : ∀ z, M.atPair μ z x → M.atPair I z (M.app G z)) :
    ¬M.sub ρ (M.app G x) := by
  intro full
  obtain ⟨W,wp,fit,k⟩ := n.small _ xv
  obtain ⟨b,f,br,fp,m,d⟩ := fit
  obtain ⟨t,tx,_⟩ := (h.law _ xv _).mp (full _ wr)
  have bp := p.trans _ rp _ br
  obtain ⟨u,up,g,onto⟩ := reverse p wp bp fp m d (k _ tx)
  have no := (v.regular _ br).quotient p bp wp rp up g onto
  have a : AdmittedTest M (fun X I z y => ∀ j, M.mem j X → graphIn M X I z j → y = j) :=
    ((graphIn_adm M 2 4 3 (by decide) (by decide) (by decide)).imp (equal M 5 3)).all 3
  obtain ⟨e,ep,l,q⟩ := p.choice _ a _ wp _ rp _ ip (by
    intro z zw
    have zp := p.trans _ wp _ zw
    by_cases hit : ∃ j, M.atPair I z j
    · obtain ⟨j,jz⟩ := hit
      have step := h.partial_value r jz
      refine ⟨_,step.2.1,?_⟩
      intro y yp edge
      have a' := (graphIn_iff p.trans ip zp yp).mp edge
      exact step.2.2.symm.trans (h.partial_value r a').2.2
    exact ⟨_,wr,fun _ yp edge => (hit ⟨_,(graphIn_iff p.trans ip zp yp).mp edge⟩).elim⟩)
  apply no _ ep l
  intro y yr
  obtain ⟨z,zx,rfl⟩ := (h.law _ xv _).mp (full _ yr)
  have zw := k _ zx
  exact ⟨_,zw,.inl (q z zw _ (p.trans _ rp _ yr)
    ((graphIn_iff p.trans ip (p.trans _ wp _ zw) (p.trans _ rp _ yr)).mpr (done z zx))).symm⟩
end Capacity
end IU13B1.Neeman
