import IU13BMountWitnessFormula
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

def Control (M : ZFCModel.{0}) (A I J : M.obj) :=
  M.ordered (num M 4) (M.ordered A (M.ordered I J))

theorem read_control (p : Local M P) (ap : M.mem A P) (ip : M.mem I P)
    (jp : M.mem J P) (bp : M.mem b P) (sp : M.mem s P) :
    ActionTest M P (Control M A I J) b s y ↔
    ∃ a, M.mem a P ∧ b = M.ordered (num M 4) a ∧ ActIn M P A I J a s y := by
  have z := p.trans _ p.nat _ (num_mem M 4)
  have v := p.ordered ip jp
  have u := p.ordered ap v
  have d := p.ordered z u
  constructor
  · rintro ⟨_,j,_,k,o,_,f,_,g,h,_,i,_,l,q,a,e,t,c,cp,r,rp,m,n,np,rn,E,ep,x,xp,w,
      r',⟨_,_,rfl,_,_,rfl,_,_,rfl,ms⟩,D,dp,read,out⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff p.trans d j k).mp o)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff p.trans u f g).mp h)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff p.trans v i l).mp q)
    exact ⟨_,e,(ordered_in_iff p.trans bp z e).mp t,_,cp,_,rp,m,_,np,rn,_,ep,_,xp,w,r',ms,_,dp,read,out⟩
  rintro ⟨a,e,t,c,cp,r,rp,m,n,np,rn,E,ep,x,xp,w,r',ms,D,dp,read,out⟩
  exact ⟨_,z,_,u,(ordered_in_iff p.trans d z u).mpr rfl,_,ap,_,v,(ordered_in_iff p.trans u ap v).mpr rfl,
    _,ip,_,jp,(ordered_in_iff p.trans v ip jp).mpr rfl,_,e,(ordered_in_iff p.trans bp z e).mpr t,
    _,cp,_,rp,m,_,np,rn,_,ep,_,xp,w,r',⟨_,sp,rfl,_,np,rfl,_,ap,rfl,ms⟩,_,dp,read,out⟩
end Calculus
end IU13B1.Neeman
