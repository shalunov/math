import RelayAttemptTreeNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 17000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem complete_actual_attempt_tree {O E J π Q A : M.obj}
    (enumerations : ∀ i e k x, M.atPair E i e → M.atPair e k x → M.mem x A) :
    ∃ R μ, (∀ P, M.mem P R ↔ ActualAttemptNode M M.omega M.empty O E J π Q P) ∧
      (∀ U V, M.atPair μ U V ↔ M.mem U R ∧ M.mem V R ∧ ActualAttemptExtends M U V) := by
  obtain ⟨W,ww⟩ := M.cartesian M.omega M.omega
  obtain ⟨B,bb⟩ := M.cartesian A Q
  obtain ⟨D,dd⟩ := M.cartesian M.omega (M.power B)
  obtain ⟨F,ff⟩ := M.cartesian (M.power W) (M.power D)
  obtain ⟨G,gg⟩ := M.cartesian M.omega F
  obtain ⟨R,μ,r,m⟩ := build_actual_attempt_tree M.omega M.empty O E J π Q G
  refine ⟨R,μ,fun P => (r P).trans ⟨And.right,?_⟩,m⟩
  rintro real
  refine ⟨?_,real⟩
  obtain ⟨n,p,g,a,rfl,rfl,nw,_,pg,_,_,rows,_,graph,atom,_,_⟩ := real
  have pW : M.mem p (M.power W) := (M.laws.power_spec _ _).mpr (by
    intro u up
    obtain ⟨i,j,ii,jj,rfl⟩ := pg.1 _ up
    exact (ww _).mpr ⟨i,j,M.omega_ord.1 _ nw _ ii,jj,rfl⟩)
  have gD : M.mem g (M.power D) := (M.laws.power_spec _ _).mpr (by
    intro v vg
    obtain ⟨i,σ,rfl⟩ := graph _ vg
    obtain ⟨k,pk⟩ := (rows i).mpr ⟨σ,vg⟩
    obtain ⟨_,iw⟩ := pair_domain pg.map pk
    obtain ⟨e,C,ee,dc,sg,_⟩ := atom _ _ vg
    have sb : M.sub σ B := by
      intro u us
      obtain ⟨x,y,xd,yq,rfl⟩ := sg.1 _ us
      obtain ⟨l,_,lx⟩ := (dc _).mp xd
      exact (bb _).mpr ⟨x,y,enumerations _ _ _ _ ee lx,yq,rfl⟩
    exact (dd _).mpr ⟨i,σ,iw,(M.laws.power_spec _ _).mpr sb,rfl⟩)
  exact (gg _).mpr ⟨n,_,nw,(ff _).mpr ⟨p,g,pW,gD,rfl⟩,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
