import IU11121RowsFusionScale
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

theorem dDecidingFront (std : StandardApp V) (κ : Measured.Kind)
    (Φ N p D₀ a b L m q U l : Nat) :
    V.D (fun z => DecidingFront V κ (z Φ) (z N) (z p) (z D₀) (z a) (z b) (z L) (z m)
      (z q) (z U) (z l)) := by
  unfold DecidingFront RootSlice
  repeat' first | apply dDeciding std | apply codeNode std | apply D.sub | apply D.iff | apply D.some | apply D.atom | apply D.both | apply D.every | apply D.imp | apply lifteq | apply tApp std | apply tIndex

theorem change_decisions (df : DecidingFront V κ Φ N p D α.val (α+1).val L m q U l)
    (ref : InternalTree.Refines V.toSets p P)
    (ba : β ≤ α) (le : V.sub i L) :
    DecidingFront V κ Φ N P D β.val (β+1).val i m q U l := by
  intro x j mx nx lj
  obtain ⟨v,w,S,mv,vx,sl,X,u,k,mu,cu,up,wu,cw,tr,nn,nv,lk,mass,floor⟩ :=
    df x j mx nx lj
  exact ⟨v,w,S,mv,vx,sl,X,u,k,mu,cu,InternalTree.trans _ up ref,wu,cw,tr,nn,nv,
    join_sub (V:=V) le lk,high_reduce tr.2.1 mass ba,floor⟩

def Renewal (V : ZFCModel.{0}) (κ : Measured.Kind)
    (Φ N P D₀ p v a b m j t z L M q U : V.obj) :=
  InternalTree.Tree V.toSets κ Φ N q U v ∧ InternalTree.Refines V.toSets q p ∧
  Norms V.toSets U q ∧ MinNorm V q U m ∧ Sustains V κ N q U v a b ∧
    ∃ l, V.mem l j ∧ DecidingFront V κ Φ N P D₀ t z L M q U l

theorem dRenewal (std : StandardApp V) (κ : Measured.Kind)
    (Φ N P D₀ p v a b m j t z L M q U : Nat) :
    V.D (fun x => Renewal V κ (x Φ) (x N) (x P) (x D₀) (x p) (x v) (x a) (x b)
      (x m) (x j) (x t) (x z) (x L) (x M) (x q) (x U)) := by
  unfold Renewal
  repeat' first | apply dDecidingFront std | apply codeTree std | apply codeRefines std | apply codeNorms std | apply dMinNorm std | apply dSustains std | apply D.some | apply D.atom | apply D.both

theorem renewal_choice {D₀ : V.obj} (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (all : ∀ v, V.mem v A → ∃ q U, Renewal V κ Φ N P D₀ p v a b m V.omega t z L M.val q U) :
    ∃ π τ f, V.Map f A V.omega ∧ ∀ v, V.mem v A →
      InternalTree.Tree V.toSets κ Φ N (V.app π v) (V.app τ v) v ∧
      InternalTree.Refines V.toSets (V.app π v) p ∧ Norms V.toSets (V.app τ v) (V.app π v) ∧
      MinNorm V (V.app π v) (V.app τ v) m ∧
      Sustains V κ N (V.app π v) (V.app τ v) v a b ∧
      DecidingFront V κ Φ N P D₀ t z L M.val (V.app π v) (V.app τ v) (V.app f v) := by
  obtain ⟨H,nh⟩ := all_nodes std κ sc
  obtain ⟨J,pj⟩ := V.cartesian H (tower V V.omega 10)
  obtain ⟨C,pr⟩ := V.cartesian (V.power J) (V.power T)
  obtain ⟨s,rs⟩ := V.relate A C
    (push Φ (push N (push P (push D₀ (push p (push a (push b (push m (push V.omega
      (push t (push z (push L (V.env M.val)))))))))))))
    (fun x => ∃ q U, x 1 = V.ordered q U ∧ Renewal V κ (x 2) (x 3) (x 4) (x 5) (x 6) (x 0)
      (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13) (x 14) q U)
    (by repeat' first | apply dRenewal std | apply D.orderedEq | apply D.some | apply D.both)
  obtain ⟨g,mg,ev⟩ := select rs (by
    intro v mv
    obtain ⟨q,U,h⟩ := all _ mv
    have box := shaped_bounded sc pj nh (tree_shaped h.1)
    have sub := refined_domain tree h.1 h.2.1
    exact ⟨_,(pr _).mpr ⟨q,U,(V.laws.power_spec _ _).mpr box,(V.laws.power_spec _ _).mpr sub,rfl⟩,
      q,U,rfl,h⟩)
  obtain ⟨π,τ,_,_,eq⟩ := pair_components pr mg
  have hv (v) (mv : V.mem v A) :
      Renewal V κ Φ N P D₀ p v a b m V.omega t z L M.val (V.app π v) (V.app τ v) := by
    obtain ⟨q,U,e,h⟩ := ev _ mv
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) ((eq _ mv).symm.trans e)
    exact h
  obtain ⟨u,ru⟩ := V.relate A V.omega
    (push Φ (push N (push P (push D₀ (push t (push z (push L (push M.val (push π (V.env τ))))))))))
    (fun x => ∃ q U, q = V.app (x 10) (x 0) ∧ U = V.app (x 11) (x 0) ∧
      DecidingFront V κ (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) q U (x 1))
    (by repeat' first | apply dDecidingFront std | apply D.some | apply D.both | apply lifteq | apply tApp std | apply tIndex)
  obtain ⟨f,mf,ef⟩ := select ru (by
    intro v mv
    obtain ⟨l,ml,h⟩ := (hv _ mv).2.2.2.2.2
    exact ⟨l,ml,_,_,rfl,rfl,h⟩)
  refine ⟨π,τ,f,mf,?_⟩
  intro v mv
  obtain ⟨tr,ref,nn,mn,ms,_⟩ := hv _ mv
  obtain ⟨_,_,rfl,rfl,h⟩ := ef _ mv
  exact ⟨tr,ref,nn,mn,ms,h⟩

end
end IU11121.Spectra.FreshRows
