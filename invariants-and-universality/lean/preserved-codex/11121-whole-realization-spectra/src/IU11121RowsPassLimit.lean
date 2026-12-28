import IU11121RowsWordTrial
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

def PrefixClosed (V : ZFCModel.{0}) (E : V.obj) :=
  ∀ q v w i j, V.atPair E q w → V.Map w j V.omega → V.Map v i V.omega → V.sub v w → V.atPair E q v

def AlongPath (V : ZFCModel.{0}) (κ : Measured.Kind) (side : Bool)
    (Φ N p T E s x y : V.obj) :=
  FitsOutput V side s x y ∧
    ∀ k i v, Node V.toSets κ N s k → V.sub i k → V.Map v i V.omega → V.sub v x →
      CanRead V κ Φ N p T E s v

theorem dAlongPath (std : StandardApp V) (κ : Measured.Kind) (side : Bool)
    (Φ N p T E s x y : Nat) :
    V.D (fun z => AlongPath V κ side (z Φ) (z N) (z p) (z T) (z E) (z s) (z x) (z y)) := by
  unfold AlongPath
  repeat' first | apply dFitsOutput std | apply dCanRead std | apply codeNode std | apply liftgraph |
    apply D.sub | apply D.every | apply D.imp | apply D.both | apply tOmega | apply tIndex

theorem common_submap {A' B' C' : V.obj}
    (m1 : V.Map v i A') (m2 : V.Map w j B') (m3 : V.Map x a C')
    (vx : V.sub v x) (wx : V.sub w x) (ij : V.sub i j) : V.sub v w := by
  intro z mz
  obtain ⟨t,mt,rfl⟩ := m1.1 _ mz
  have e := (map_at m3 (vx _ (m1.2 _ mt).2)).symm.trans (map_at m3 (wx _ (m2.2 _ (ij _ mt)).2))
  rw [e]
  exact (m2.2 _ (ij _ mt)).2

theorem pull_along (sc : Scale V.toSets Φ N)
    (closed : PrefixClosed V E) (mx : V.Map x V.omega V.omega) (my : V.Map y V.omega V.two)
    (ns : Node V.toSets κ N s k) (sw : V.sub s w) (ka : V.sub k a)
    (mu : V.Map u a V.omega) (mv : V.Map v a V.two) (ux : V.sub u x) (vy : V.sub v y)
    (ok : CanRead V κ Φ N p T E w u) (fit : FitsOutput V side w u v) :
    AlongPath V κ side Φ N p T E s x y := by
  constructor
  · cases side
    · rfl
    intro i z sz
    have mi := ka _ (pair_domain (node_map sc ns) sz).1
    rw [map_at mx (ux _ (mu.2 _ mi).2),map_at my (vy _ (mv.2 _ mi).2)]
    exact fit i z (sw _ sz)
  intro j i b ns' ij mb bx t ht
  obtain rfl := node_level ns ns'
  obtain ⟨q,aq,eq⟩ := ok _ ⟨ht.1,fun _ m => sw _ (ht.2.1 _ m),ht.2.2⟩
  exact ⟨q,aq,closed q b u i _ eq mu mb (common_submap mb mu mx bx ux (fun _ m => ka _ (ij _ m)))⟩

def FrequentPass (V : ZFCModel.{0}) (κ : Measured.Kind) (side : Bool)
    (Φ N p T r E x y : V.obj) :=
  ∀ l, V.mem l V.omega → ∃ a u v, V.mem a V.omega ∧ V.sub l a ∧
    V.Map u a V.omega ∧ V.Map v a V.two ∧ V.sub u x ∧ V.sub v y ∧
      PassWord V κ side Φ N p T r E a u v

theorem pass_limit (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r) (nn : Norms V.toSets T p)
    (closed : PrefixClosed V E) (mx : V.Map x V.omega V.omega) (my : V.Map y V.omega V.two)
    (freq : FrequentPass V κ side Φ N p T r E x y) :
    ∃ q U, InternalTree.Condition V.toSets κ Φ N q ∧ InternalTree.Refines V.toSets q p ∧
      InternalTree.Tree V.toSets κ Φ N q U r ∧ ∀ s, V.mem s U → AlongPath V κ side Φ N p T E s x y := by
  obtain ⟨B,bd⟩ := V.cut T (push Φ (push N (push p (push T (push E (push x (V.env y)))))))
    (fun z => ¬AlongPath V κ side (z 1) (z 2) (z 3) (z 4) (z 5) (z 0) (z 6) (z 7))
    (by apply D.neg; apply dAlongPath std)
  obtain ⟨q,U,cq,qp,tr,dis⟩ := capture_from_deep std sc tree nn (B:=B) (by
    intro l ml
    obtain ⟨a,u,v,ma,la,mu,mv,ux,vy,C,all,ok⟩ := freq l ml
    refine ⟨C,a,ma,la,all,?_⟩
    intro s k w _ ns mk bad mw nw sw
    by_contra no
    obtain ⟨rd,fit⟩ := ok _ mw nw no
    let j : Iℕ V := ⟨k,ns.1⟩
    let h : Iℕ V := ⟨a,ma⟩
    have lt : j < h := ProductSpace.N.lt.mpr (la _ mk)
    exact ((bd _).mp bad).2 (pull_along sc closed mx my ns sw (ProductSpace.N.sub.mp lt.le)
      mu mv ux vy rd fit))
  exact ⟨q,U,cq,qp,tr,fun s ms => Classical.byContradiction fun no => dis _ ms
    ((bd _).mpr ⟨refined_domain tree tr qp _ ms,no⟩)⟩

end
end IU11121.Spectra.FreshRows
