import IU11121RowsHeavyName
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

def BranchOf (V : ZFCModel.{0}) (x A : V.obj) :=
  ∀ i v, V.mem i V.omega → V.Map v i V.omega → V.sub v x → V.mem v A

def ForcesBranch (P : Presentation O) (q x τ : V.obj) :=
  ∀ G (g : Generic O G), q ∈ G → BranchOf (extension P g) (check P g x) (g.name τ)

theorem accepts_name [Countable V.obj] (mn : V.Map N V.omega V.omega)
    {P : Presentation (InternalTree.order V.toSets κ Φ N)}
    (cp : InternalTree.Condition V.toSets κ Φ N p)
    (cq : InternalTree.Condition V.toSets κ Φ N q)
    (qp : InternalTree.Refines V.toSets q p)
    (heavy : ForcesHeavy P p N e f τ) (tab : NameTable P N τ E)
    (accept : AcceptsPath V κ Φ N q E x) : ForcesBranch P q x τ := by
  intro G g mq i v mi mv vx
  have h := ground_change P g
  obtain ⟨j,mj,rfl⟩ := h.naturals mi
  rw [← h.omega] at mv
  obtain ⟨u,mu,rfl⟩ := h.finite_map (h.finite (finite_num V mj)) mv
  have ux := (h.sub _ _).mp vx
  apply all_possible P _ g mq
  intro z zq
  have eu := accept z j u zq.1 zq.2.2 mj mu ux
  have du := table_legal tab z u j mj mu eu
  obtain ⟨_,k,w,_,_,uw,yes⟩ := (tab _ _).mp eu
  obtain ⟨H,g',mz,mw⟩ := (possible_member P zq.1).mp yes
  have mp := g'.weaker _ mz _ (zq.trans ⟨cq,cp,qp⟩)
  have h' := ground_change P g'
  exact (possible_member P zq.1).mpr ⟨H,g',mz,(heavy _ g' mp).1 (check P g' w) (check P g' j) (check P g' u) mw
    ((h'.nat _).mpr mj) (h'.word mn (V.omega_ord.1 _ mj) du) ((h'.sub _ _).mpr uw)⟩

def NamedOutcome (P : Presentation (InternalTree.order V.toSets κ Φ N)) (side : Bool)
    (p τ d C J w : V.obj) :=
  ∃ x y, DigitWord V N V.omega x ∧ V.Map y V.omega V.two ∧ JointCode V d C V.omega J x y w ∧
    ∃ q U r, InternalTree.Condition V.toSets κ Φ N q ∧ InternalTree.Refines V.toSets q p ∧
      InternalTree.Tree V.toSets κ Φ N q U r ∧ ForcesBranch P q x τ ∧
        ∀ s, V.mem s U → FitsOutput V side s x y

theorem named_hit [Countable V.obj] (std : StandardApp V) (sc : Scale V.toSets Φ N)
    {P : Presentation (InternalTree.order V.toSets κ Φ N)}
    (cp : InternalTree.Condition V.toSets κ Φ N p) (ok : side = true → κ = .star)
    (me : V.mem e V.omega) (df : DigitWord V N e f) (heavy : ForcesHeavy P p N e f τ)
    (bk : DigitBook V N d C) (db : BitDomain V d V.omega J)
    (jb : JointBits V d V.omega L) (law : Data V L Z b c g μ) :
    ∃ A, IU11121.Positive V.toSets b μ A ∧ ∀ w, V.mem w A → NamedOutcome P side p τ d C J w := by
  obtain ⟨E,tab⟩ := name_table std P N τ
  obtain ⟨A,pos,all⟩ := measured_hit std sc cp ok me df (table_ample std sc cp df heavy tab)
    (table_legal tab) (table_closed tab) (table_stable tab) bk db jb law
  refine ⟨A,pos,?_⟩
  intro w mw
  obtain ⟨x,y,dx,my,code,q,U,r,cq,qp,tr,acc,fit⟩ := all _ mw
  exact ⟨x,y,dx,my,code,q,U,r,cq,qp,tr,accepts_name sc.2.1 cp cq qp heavy tab acc,fit⟩

end
end IU11121.Spectra.FreshRows
