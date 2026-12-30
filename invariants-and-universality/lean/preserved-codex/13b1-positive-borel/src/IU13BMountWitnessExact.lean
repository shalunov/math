import IU13BMountWitnessRead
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

namespace Calculus
open HullCode
variable {f h b c d t' I' T' : M.obj}

open HullCode.Book

theorem action_rule (p : Local M P) (ap : M.mem A P)
    (r : TruthCodes M P A B I) (u : Agreement M P A C J) :
    Expresses M P (Action M A I C) := by
  have d := p.ordered (p.trans _ p.nat _ (num_mem M 4))
    (p.ordered ap (p.ordered r.inside u.inside))
  refine ⟨Control M A I J,d,_,action_adm _,?_⟩
  intro b s y bp sp yp
  rw [read_control p ap r.inside u.inside bp sp]
  constructor
  · rintro ⟨a,e,l,c,cp,i,ip,o,n,np,h,E,ep,z,zp,t,g,m,D,dp,read,out⟩
    have q := (ordered_in_iff p.trans e cp ip).mp o
    have j := (graphIn_iff p.trans r.inside cp zp).mp g
    rw [(ordered_in_iff p.trans zp np ep).mp t] at j
    have ms := (mapInRank_iff p.trans np ap sp).mp m
    have mt := (r.typed _ _ _ j).2.2.2
    have k : SkFiber M A n E i s D := (read_iff p.trans ap dp
      (fun _ xa => rowWitness_iff p.trans sp ep ip (p.trans _ ap _ xa) ms mt)).mp read
    exact ⟨_,_,_,_,_,q ▸ l,j,h,ms,k,(u.same _ dp _).mp
      ((graphIn_iff p.trans u.inside dp yp).mp out)⟩
  rintro ⟨c,i,n,E,D,rfl,j,h,ms,k,out⟩
  obtain ⟨_,nw,ep,mt⟩ := r.typed _ _ _ j
  obtain ⟨_,e⟩ := components p.trans bp
  obtain ⟨cp,ip⟩ := components p.trans e
  have np := p.trans _ p.nat _ nw
  have zp := p.ordered np ep
  have dp := fiber_inside p ap sp ep ip ms mt k
  exact ⟨_,e,rfl,_,cp,_,ip,(ordered_in_iff p.trans e cp ip).mpr rfl,
    _,np,h,_,ep,_,zp,(ordered_in_iff p.trans zp np ep).mpr rfl,
    (graphIn_iff p.trans r.inside cp zp).mpr j,(mapInRank_iff p.trans np ap sp).mpr ms,_,dp,
    (read_iff p.trans ap dp (fun _ xa => rowWitness_iff p.trans sp ep ip (p.trans _ ap _ xa) ms mt)).mpr k,
    (graphIn_iff p.trans u.inside dp yp).mpr ((u.same _ dp _).mpr out)⟩
end Calculus
end IU13B1.Neeman
