import IU11121RowsAvoidanceCode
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

theorem avoiding_approx (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (all : ∀ j, V.mem j V.omega → ∃ q, AvoidingTree V κ Φ N p r B a b e j q) :
    ∃ q U, InternalTree.Tree V.toSets κ Φ N q U r ∧
      ∀ L : Iℕ V, ∃ j w, V.mem j V.omega ∧ V.sub L.val j ∧
        AvoidingTree V κ Φ N p r B a b e j w ∧ MatchBelow V κ N w q L.val := by
  obtain ⟨T,allT⟩ := all_nodes std κ sc
  obtain ⟨J,pr⟩ := V.cartesian T (tower V V.omega 10)
  obtain ⟨R,rel⟩ := V.relate V.omega (V.power J)
    (push Φ (push N (push p (push r (push B (push a (push b (V.env e))))))))
    (fun z => AvoidingTree V κ (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 0) (z 1))
    (dAvoidingTree std κ 5 6 7 8 9 10 11 12 0 1)
  obtain ⟨q,sh,approx⟩ := label_cluster std sc (κ:=κ) rel (by
    intro j mj
    obtain ⟨q,hq⟩ := all j mj
    obtain ⟨S,tr,hh⟩ := hq
    exact ⟨q,(V.laws.power_spec _ _).mpr (shaped_bounded sc pr allT (tree_shaped tr)),S,tr,hh⟩) (by
    rintro j w _ _ ⟨_,tr,_⟩
    exact tree_shaped tr)
  obtain ⟨U,tr⟩ := limit_tree std sc (r:=r) (q:=q) (κ:=κ) ⟨sh,by
    intro L
    obtain ⟨_,w,_,_,_,⟨S,tw,_⟩,eq⟩ := approx L
    exact ⟨w,S,tw,eq⟩⟩
  refine ⟨q,U,tr,?_⟩
  intro L
  obtain ⟨j,w,mj,le,_,aw,eq⟩ := approx L
  exact ⟨j,w,mj,le,aw,eq⟩

theorem avoiding_limit (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r) (norm : Norms V.toSets T p)
    (ap : 0 < α)
    (all : ∀ j, V.mem j V.omega →
      ∃ q, AvoidingTree V κ Φ N p r B α.val β.val δ.val j q) :
    ∃ q U, InternalTree.Condition V.toSets κ Φ N q ∧ InternalTree.Refines V.toSets q p ∧
      InternalTree.Tree V.toSets κ Φ N q U r ∧ Disjoint V.toSets U B := by
  obtain ⟨q,U,tr,sample⟩ := avoiding_approx std sc all
  obtain ⟨_,mq⟩ := tr.1
  have sustain : Sustains V κ N q U r α.val β.val := by
    intro i mi
    let L : Iℕ V := ⟨i,mi⟩
    obtain ⟨j,w,_,le,⟨_,tw,_,_,att,_⟩,eq⟩ := sample (L+1)
    have sub : V.sub L.val j := join_sub (V:=V)
      (ProductSpace.N.sub.mp (plus_incr L ProductSpace.N.one_pos).le) le
    exact match_attains tw tr eq (α:=L) (by rw [← next_val];exact fun _ m => m)
      (attain_mono att sub)
  have at_s (s) (ms : V.mem s U) :
      ¬V.mem s B ∧ ∃ w A, InternalTree.Refines V.toSets w p ∧ NearNorm V p w A δ.val ∧
        V.mem s A ∧ (∃ x, V.atPair w s x) ∧ V.app w s = V.app q s := by
    obtain ⟨_,_,k,_,_,_,_,nd,_⟩ := tr.2.2 _ ms
    obtain ⟨j,w,_,le,⟨A,tw,wp,near,_,avoid⟩,eq⟩ := sample (upto V k)
    obtain ⟨_,mw⟩ := tw.1
    have mk := upto_mem nd.1
    have ma := (match_domain mw mq eq nd mk).mpr ms
    exact ⟨avoid s k ma nd (le _ mk),w,A,wp,near,ma,⟨_,(mw.2 _ ma).2⟩,match_value mw mq eq nd mk ms⟩
  have ref : InternalTree.Refines V.toSets q p := by
    rintro s ⟨v,mv⟩
    obtain ⟨_,w,_,wp,_,_,mem,eq⟩ := at_s s (pair_domain mq mv).1
    obtain ⟨m,lo⟩ := wp s mem
    exact ⟨m,fun k n g P c => lo k n g P (eq.trans c)⟩
  have near : NearNorm V p q U δ.val := by
    intro s k n g P ms c
    obtain ⟨_,_,_,_,h,m,_,eq⟩ := at_s s ms
    exact h s k n g P m (eq.trans c)
  exact ⟨q,U,⟨U,r,tr,near_norms tree tr ref norm near,sustained_positive tr.2.1 ap sustain⟩,
    ref,tr,fun s m => (at_s s m).1⟩

end
end IU11121.Spectra.FreshRows
