import PermJoinEquivariance
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
open IU16410 Classical
noncomputable section
universe u
namespace IU874.PermJoin
variable {M : Sets.{u}} (z : ZF M)
variable {C I J a b G H U K L δ F Q X Y P W R S Z E d f : M.obj}
variable {x y g h q r w o p t : M.obj}

open IU823FO
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ} {u v l : Γ → B.obj}
variable {x' r' y' o' T : M.obj}

def Together (M : Sets.{u}) (C b U K L δ x r y : M.obj) :=
  (∀ j, M.mem j K → Block M C b U δ x j (M.app y j)) ∧
  ∀ j, M.mem j L → M.app y j = M.app r j

def Splice (M : Sets.{u}) (C R b U K L δ q p o : M.obj) :=
  ∃ x r y, M.mem x p ∧ M.mem r q ∧ M.mem y o ∧ Copies M L y r ∧
    ∀ j, M.mem j K → ∃ d, M.atPair y j d ∧ Cell M C R b U δ x j d

def Record (M : Sets.{u}) (C R b U K L δ Q X t o : M.obj) :=
  ∃ q p, M.mem q Q ∧ M.mem p X ∧ t = M.ordered q p ∧ Splice M C R b U K L δ q p o

theorem dSplice (C R b U K L δ : B.obj) (dq : V A u) (dp : V A v) (dO : V A l) :
    D A (fun a => Splice B.toSets C R b U K L δ (u a) (v a) (l a)) := by
  unfold Splice
  apply D.ex
  apply D.ex
  apply D.ex
  refine ((V.last _).up.up.mem dp.up.up.up).and (((V.last _).up.mem dq.up.up.up).and
    (((V.last _).mem dO.up.up.up).and ((dCopies L (V.last _) (V.last _).up).and ?_)))
  apply D.all
  refine ((V.last _).mem (V.const K)).imp ?_
  apply D.ex
  exact (atD (V.last _).up.up (V.last _).up (V.last _)).and
    (dCell C R b U δ (V.last _).up.up.up.up (V.last _).up (V.last _))

theorem dRecord (C R b U K L δ Q X : B.obj) (dt : V A u) (do' : V A v) :
    D A (fun a => Record B.toSets C R b U K L δ Q X (u a) (v a)) := by
  unfold Record
  apply D.ex
  apply D.ex
  exact ((V.last _).up.mem (V.const Q)).and (((V.last _).mem (V.const X)).and
    ((dt.up.up.eq ((V.last _).up.ord (V.last _))).and
      (dSplice C R b U K L δ (V.last _).up (V.last _) do'.up.up)))

include z
theorem record_pair (m : M.mem q Q) (n : M.mem p X) :
    Record M C R b U K L δ Q X (M.ordered q p) o ↔ Splice M C R b U K L δ q p o := by
  constructor
  · rintro ⟨_,_,_,_,e,k⟩
    obtain ⟨rfl,rfl⟩ := z.orderedEq e
    exact k
  · exact fun h => ⟨q,p,m,n,rfl,h⟩

theorem splice_iff (cr : CodesRed M C R) (hb : M.Map b J C)
    (dg : Diagram M I J G H U K L δ)
    (hx : Quotient M C I G X) (hq : Quotient M C L F Q) (hy : Quotient M C J H Y)
    (m : M.mem q Q) (n : M.mem p X) (a' : M.mem o Y) :
    Splice M C R b U K L δ q p o ↔
      ∃ x r y, M.mem x p ∧ M.mem r q ∧ M.mem y o ∧ Together M C b U K L δ x r y := by
  have lj : M.sub L J := fun _ t => ((dg.rest _).mp t).1
  constructor
  · rintro ⟨x,r,y,u₁,u₂,u₃,c,k⟩
    have yt := orbit_tuple hy a' u₃
    refine ⟨x,r,y,u₁,u₂,u₃,?_,(copies_iff z lj yt.1 (orbit_tuple hq m u₂).1).mp c⟩
    intro j w
    obtain ⟨d,e,cell⟩ := k _ w
    rw [z.app_eq yt.1 e]
    exact (cell_iff z cr hb dg.sub dg.fn (orbit_tuple hx n u₁) (dg.marked _ w) d).mp cell
  · rintro ⟨x,r,y,u₁,u₂,u₃,k,c⟩
    have yt := orbit_tuple hy a' u₃
    refine ⟨x,r,y,u₁,u₂,u₃,(copies_iff z lj yt.1 (orbit_tuple hq m u₂).1).mpr c,?_⟩
    intro j w
    exact ⟨_,(yt.1.2 _ (dg.marked _ w)).2,
      (cell_iff z cr hb dg.sub dg.fn (orbit_tuple hx n u₁) (dg.marked _ w) _).mpr (k _ w)⟩

theorem assemble (hc : maps M M.omega M.two C) (dd : doubling M d)
    (ml : MachineLaws M C d) (cr : CodesRed M C R)
    (hi : KF M I) (hb : M.Map b J C) (dg : Diagram M I J G H U K L δ)
    (hx : tuple M C I x) (hr : tuple M C L r) :
    ∃ y, tuple M C J y ∧ Together M C b U K L δ x r y := by
  obtain ⟨v,hv,k⟩ := marked_array z hc dd ml cr hi hb dg.sub dg.marked dg.fn hx
  obtain ⟨y,hy,yk,yl⟩ := glue_tuple z dg.marked dg.rest hv hr
  have lj : M.sub L J := fun _ t => ((dg.rest _).mp t).1
  refine ⟨y,hy,?_,(copies_iff z lj hy.1 hr.1).mp yl⟩
  intro j m
  rw [(copies_iff z dg.marked hy.1 hv.1).mp yk j m]
  exact k j m

/-- For *every* pair of changes of representatives, the resulting two ordered
arrays differ by one actual member of H. No system of representatives occurs. -/
theorem readback (ml : MachineLaws M C d) (hi : KF M I) (hj : KF M J)
    (ag : action M C I a G) (ah : action M C J b H)
    (dg : Diagram M I J G H U K L δ) (ind : Induced M H K L F)
    (hx : Quotient M C I G X) (hq : Quotient M C L F Q)
    (m : M.mem q Q) (n : M.mem p X)
    (u : M.mem x p) (u' : M.mem x' p) (v : M.mem r q) (v' : M.mem r' q)
    (w : Together M C b U K L δ x r y) (w' : Together M C b U K L δ x' r' y') :
    ∃ k, M.mem k H ∧ ∀ j, M.mem j J → M.app y' j = M.app y (M.app k j) := by
  have lj : M.sub L J := fun _ t => ((dg.rest _).mp t).1
  obtain ⟨_,_,_,af⟩ := z.induced_action ah dg.marked dg.rest ind
  obtain ⟨_,g,hg,eg⟩ := (centered z hi ag hx n u _).mp u'
  obtain ⟨_,s,hs,es⟩ := (centered z (z.restricted_KF hj lj) af hq m v _).mp v'
  obtain ⟨h,hh,fix,e⟩ := dg.align g hg
  obtain ⟨k,hk,a₁,a₂⟩ := simultaneous ah dg.marked dg.rest ind hh fix hs
  refine ⟨k,hk,?_⟩
  intro j jm
  by_cases t : M.mem j K
  · rw [a₁ _ t]
    exact block_move z ml dg ag ah hg hh e eg t (w.1 _ (fiber_move dg ag ah hg hh e t).1) (w'.1 _ t)
  · have l := (dg.rest _).mpr ⟨jm,t⟩
    rw [a₂ _ l,w'.2 _ l,es _ l,w.2 _ ((af.2.2 _ hs).1.2 _ l).1]

end IU874.PermJoin
