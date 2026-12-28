import IU4101SyncProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101Sync
open IU16410 IU823FO IU4101ChartLift IU4101CodedForce IU4101ADRecoding
open IU4102 IU4103 IU4101InternalCollapse
universe u
variable {M : Model.{u}}
local instance (M : Model.{u}) : Membership M.obj M.obj := membership M
noncomputable section
set_option maxHeartbeats 1500000

structure Square (P Q G J W K : M.obj) : Prop where
  left : ∀ p r, Below G r p ↔ r ∈ P ∧ p ∈ P ∧ sub p r
  right : ∀ q s, Below J s q ↔ s ∈ Q ∧ q ∈ Q ∧ sub q s
  prod : ∀ z, z ∈ W ↔ ProductRow P Q z
  order : ∀ z t, Below K z t ↔ ProductBelow P Q z t
  frame : Frame W K

def Projects (F X Y : M.obj) : Prop :=
  (∀ p, p ∈ X ↔ ∃ z q, z ∈ F ∧ pair z p q) ∧
  (∀ q, q ∈ Y ↔ ∃ z p, z ∈ F ∧ pair z p q)

variable {P Q G J W K F X Y : M.obj}

theorem project (H : ZF M.obj) (d : Square P Q G J W K)
    (fil : DirectedFilter W K F) :
    ∃ X Y, Projects F X Y ∧ DirectedFilter P G X ∧ DirectedFilter Q J Y := by
  have legal (z p q : M.obj) (zf : z ∈ F) (pq : pair z p q) : p ∈ P ∧ q ∈ Q := by
    obtain ⟨p',q',pp,qq,pq'⟩ := (d.prod z).mp (fil.1 z zf)
    obtain ⟨rfl,rfl⟩ := pairInj pq pq'
    exact ⟨pp,qq⟩
  obtain ⟨X,hx⟩ := IU4103.sep H P (fun p => ∃ z q, z ∈ F ∧ pair z p q)
    (Form.ex (Form.ex (Form.both (.mem 1 3) (Form.pairF 1 2 0)))) (fun _ => F)
    (by intros; simp only [Form.exS,Form.andS,Form.pairS,sat,IU4102.push])
  obtain ⟨Y,hy⟩ := IU4103.sep H Q (fun q => ∃ z p, z ∈ F ∧ pair z p q)
    (Form.ex (Form.ex (Form.both (.mem 1 3) (Form.pairF 1 0 2)))) (fun _ => F)
    (by intros; simp only [Form.exS,Form.andS,Form.pairS,sat,IU4102.push])
  have pro : Projects F X Y :=
    ⟨fun p => (hx p).trans ⟨And.right,fun h => by
        obtain ⟨z,q,zf,zp⟩ := h
        exact ⟨(legal z p q zf zp).1,z,q,zf,zp⟩⟩,
      fun q => (hy q).trans ⟨And.right,fun h => by
        obtain ⟨z,p,zf,zp⟩ := h
        exact ⟨(legal z p q zf zp).2,z,p,zf,zp⟩⟩⟩
  have joint (z u p q r s : M.obj) (zf : z ∈ F) (uf : u ∈ F)
      (zp : pair z p q) (up : pair u r s) :
      ∃ a b, a ∈ X ∧ b ∈ Y ∧ Below G a p ∧ Below G a r ∧ Below J b q ∧ Below J b s := by
    obtain ⟨v,vf,vz,vu⟩ := fil.2 z u zf uf
    obtain ⟨a,b,p',q',aP,bQ,pP,qQ,vp,zp',pa,qb⟩ := (d.order v z).mp vz
    obtain ⟨a',b',r',s',_,_,rP,sQ,vp',up',ra,sb⟩ := (d.order v u).mp vu
    obtain ⟨rfl,rfl⟩ := pairInj zp zp'
    obtain ⟨rfl,rfl⟩ := pairInj up up'
    obtain ⟨rfl,rfl⟩ := pairInj vp vp'
    exact ⟨a,b,(pro.1 a).mpr ⟨v,b,vf,vp⟩,(pro.2 b).mpr ⟨v,a,vf,vp⟩,
      (d.left p a).mpr ⟨aP,pP,pa⟩,(d.left r a).mpr ⟨aP,rP,ra⟩,
      (d.right q b).mpr ⟨bQ,qQ,qb⟩,(d.right s b).mpr ⟨bQ,sQ,sb⟩⟩
  refine ⟨X,Y,pro,⟨fun p pf => ((hx p).mp pf).1,?_⟩,
    ⟨fun q qf => ((hy q).mp qf).1,?_⟩⟩
  · intro p r px rx
    obtain ⟨z,q,zf,zp⟩ := (pro.1 p).mp px
    obtain ⟨u,s,uf,up⟩ := (pro.1 r).mp rx
    obtain ⟨a,_,ax,_,ap,ar,_⟩ := joint z u p q r s zf uf zp up
    exact ⟨a,ax,ap,ar⟩
  · intro q s qy sy
    obtain ⟨z,p,zf,zp⟩ := (pro.2 q).mp qy
    obtain ⟨u,r,uf,up⟩ := (pro.2 s).mp sy
    obtain ⟨_,b,_,by',_,_,bq,bs⟩ := joint z u p q r s zf uf zp up
    exact ⟨b,by',bq,bs⟩

def BothHit (X Y : M.obj) (R : BiTest M) : Prop :=
  ∀ i, ∃ p q, p ∈ X ∧ q ∈ Y ∧ R i p q

theorem paired_hit {R : BiTest M} (pr : Projects F X Y) (hit : Hits F (liftTest R)) :
    BothHit X Y R := by
  intro i
  obtain ⟨z,zf,p,q,pq,x⟩ := hit i
  exact ⟨p,q,(pr.1 p).mpr ⟨z,q,zf,pq⟩,(pr.2 q).mpr ⟨z,p,zf,pq⟩,x⟩

theorem reverse_hit {R : BiTest M} (pr : Projects F X Y)
    (hit : Hits F (liftTest (transpose R))) : BothHit Y X R := by
  intro i
  obtain ⟨p,q,px,qy,h⟩ := paired_hit pr hit i
  exact ⟨q,p,qy,px,h⟩

theorem left_hit {S : Test M} (pr : Projects F X Y)
    (hit : Hits F (liftTest (fun i p _ => S i p))) : Hits X S := by
  intro i
  obtain ⟨p,_,px,_,h⟩ := paired_hit pr hit i
  exact ⟨p,px,h⟩

theorem right_hit {S : Test M} (pr : Projects F X Y)
    (hit : Hits F (liftTest (transpose (fun i p _ => S i p)))) : Hits Y S := by
  intro i
  obtain ⟨q,_,qy,_,h⟩ := reverse_hit pr hit i
  exact ⟨q,qy,h⟩

theorem transferred {I B H e f g A : M.obj}
    (idx : Index I e) (hit : BothHit X Y (MatchTo I B H e))
    (fm : maps f M.omega A)
    (fr : ∀ k x, IU4102.val f k x ↔ ∃ p, p ∈ X ∧ IU4102.val p k x)
    (gr : ∀ k x, IU4102.val g k x ↔ ∃ q, q ∈ Y ∧ IU4102.val q k x)
    {k i x : M.obj} (ii : i ∈ I) (kx : IU4102.val f k x) (xb : x ∈ read M B i) :
    ∃ t z, IU4102.val (read M H i) t z ∧ IU4102.val g z x := by
  obtain ⟨m,em⟩ := idx.all i ii
  obtain ⟨p,q,px,qy,y,py,s⟩ := hit (cp ⟨k,(typed fm kx).1⟩ m)
  rw [lo_cp] at py
  rw [hi_cp,em] at s
  have e := unique fm ((fr k y).mpr ⟨p,px,py⟩) kx
  subst y
  obtain ⟨t,z,ht,qx⟩ := s ii xb
  exact ⟨t,z,ht,(gr z x).mpr ⟨q,qy,qx⟩⟩

end
end IU4101Sync
