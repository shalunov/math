import IU13BMountCodeSyntax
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

namespace HullCode
variable {f h b c d t' v' w' I' : M.obj}

structure Book (M : ZFCModel.{0}) (P B A K I : M.obj) : Prop where
  inside : M.mem I P
  typed : ∀ c y, M.atPair I c y → M.mem c B ∧ M.mem y A
  read : ∀ c y, M.mem c B → M.mem y A →
    (M.atPair I c y ↔ ∃ D, M.mem D P ∧ Checked M B K D ∧ M.atPair D c y)

theorem book (h : Local M P) (l : Bounds M P)
    (bp : M.mem B P) (ap : M.mem A P) (kp : M.mem K P) :
    ∃ I, Book M P B A K I := by
  obtain ⟨D,dp,z,tr⟩ := l _ (h.pair bp ap)
  have left := tr _ z B ((M.laws.pair_spec _ _ _).mpr (.inl rfl))
  have right := tr _ z A ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  obtain ⟨W,wp,w⟩ := h.square dp
  have u := h.ordered kp ap
  have v := h.ordered bp u
  obtain ⟨I,ip,p⟩ := h.sep wp v (Trace M) (trace_adm M)
  have read c y (k : M.atPair I c y) :
      M.mem c B ∧ M.mem y A ∧ ∃ J, M.mem J P ∧ Checked M B K J ∧ M.atPair J c y := by
    obtain ⟨_,_,a,_,b,o,_,d,_,e,o',_,f,_,g,o'',m,n,J,jp,t,r⟩ := (p _).mp k
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans v a b).mp o)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans b d e).mp o')
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans (h.trans _ ip _ k) f g).mp o'')
    exact ⟨m,n,J,jp,(checked_iff h.trans kp jp).mp t,(graphIn_iff h.trans jp f g).mp r⟩
  refine ⟨I,ip,fun c y k => ⟨(read _ _ k).1,(read _ _ k).2.1⟩,
    fun c y cb ya => ⟨fun k => (read _ _ k).2.2,?_⟩⟩
  rintro ⟨J,jp,t,r⟩
  have cp := h.trans _ bp _ cb
  have yp := h.trans _ ap _ ya
  exact (p _).mpr ⟨(w _).mpr ⟨_,_,tr _ left _ cb,tr _ right _ ya,rfl⟩,
    _,bp,_,u,(ordered_in_iff h.trans v bp u).mpr rfl,_,kp,_,ap,(ordered_in_iff h.trans u kp ap).mpr rfl,
    _,cp,_,yp,(ordered_in_iff h.trans (h.ordered cp yp) cp yp).mpr rfl,cb,ya,
    J,jp,(checked_iff h.trans kp jp).mpr t,(graphIn_iff h.trans jp cp yp).mpr r⟩
end HullCode
end IU13B1.Neeman
