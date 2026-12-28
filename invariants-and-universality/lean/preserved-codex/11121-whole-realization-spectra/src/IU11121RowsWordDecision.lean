import IU11121RowsPassLimit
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

def StableWords (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N E : V.obj) :=
  ∀ p q v, InternalTree.Condition V.toSets κ Φ N p → InternalTree.Condition V.toSets κ Φ N q →
    InternalTree.Refines V.toSets q p → V.atPair E q v → V.atPair E p v

def DecidesWords (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N E i D : V.obj) :=
  ∀ w u v, V.mem w D → InternalTree.Condition V.toSets κ Φ N w →
    InternalTree.Condition V.toSets κ Φ N u → InternalTree.Refines V.toSets u w →
    V.Map v i V.omega → V.atPair E w v → V.atPair E u v

def ReadsWords (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N p T E : V.obj) :=
  ∀ i, V.mem i V.omega → ∃ D, FiniteRead V κ Φ N p T D ∧ DecidesWords V κ Φ N E i D

def AcceptsPath (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N q E x : V.obj) :=
  ∀ z i v, InternalTree.Condition V.toSets κ Φ N z → InternalTree.Refines V.toSets z q →
    V.mem i V.omega → V.Map v i V.omega → V.sub v x → V.atPair E z v

theorem accepts_path (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (tr : InternalTree.Tree V.toSets κ Φ N q U r)
    (qp : InternalTree.Refines V.toSets q p)
    (stable : StableWords V κ Φ N E) (reads : ReadsWords V κ Φ N p T E)
    (all : ∀ s, V.mem s U → AlongPath V κ side Φ N p T E s x y) :
    AcceptsPath V κ Φ N q E x := by
  intro z i v cz zq mi mv vx
  obtain ⟨D₀,⟨l,B,ml,sub,_,read⟩,dec⟩ := reads i mi
  let a : Iℕ V := ⟨i,mi⟩
  let b : Iℕ V := ⟨l,ml⟩
  obtain ⟨u,Y,s,k,uz,cu,tu,_,ns,lk,_⟩ :=
    high_refinement std sc cz (a+b) 0 ProductSpace.N.one_pos
  have il := ProductSpace.N.sub.mp (show a ≤ a+b from le_add_of_nonneg_right (ProductSpace.N.nonneg _))
  have bl := ProductSpace.N.sub.mp (show b ≤ a+b from le_add_of_nonneg_left (ProductSpace.N.nonneg _))
  have uq := InternalTree.trans _ uz zq
  have up := InternalTree.trans _ uq qp
  have ms := refined_domain tree tu up _ tu.2.1
  obtain ⟨w,mw,cw,bind⟩ := read _ _ ms ns (fun _ m => lk _ (bl _ m))
  have can := (all _ (refined_domain tr tu uq _ tu.2.1)).2 _ _ _ ns
    (fun _ m => lk _ (il _ m)) mv vx
  obtain ⟨d,⟨cd,dp,Z,t,td,st⟩,allowed⟩ := can _ ⟨ms,fun _ m => m,u,cu,up,Y,s,tu,fun _ m => m⟩
  have ew := stable _ _ _ cw cd (bind _ _ _ td dp st) allowed
  exact stable _ _ _ cz cu uz (dec w u v (sub _ mw) cw cu (bind _ _ _ tu up (fun _ m => m)) mv ew)

theorem frequent_acceptance (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r) (nn : Norms V.toSets T p)
    (closed : PrefixClosed V E) (stable : StableWords V κ Φ N E) (reads : ReadsWords V κ Φ N p T E)
    (mx : V.Map x V.omega V.omega) (my : V.Map y V.omega V.two)
    (freq : FrequentPass V κ side Φ N p T r E x y) :
    ∃ q U, InternalTree.Condition V.toSets κ Φ N q ∧ InternalTree.Refines V.toSets q p ∧
      InternalTree.Tree V.toSets κ Φ N q U r ∧ AcceptsPath V κ Φ N q E x ∧
        ∀ s, V.mem s U → FitsOutput V side s x y := by
  obtain ⟨q,U,cq,qp,tr,all⟩ := pass_limit std sc tree nn closed mx my freq
  exact ⟨q,U,cq,qp,tr,accepts_path std sc tree tr qp stable reads all,fun _ m => (all _ m).1⟩

end
end IU11121.Spectra.FreshRows
