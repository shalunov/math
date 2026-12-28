import IU1772ThinIncidence
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
open IUActualGroundForcing ZFSet
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


theorem transfer_small (sub : M ⊆ N) (sm : SmallIn M n a) : SmallIn N n a := by
  obtain ⟨k,l,o,f,m,r⟩ := sm
  exact ⟨k,l,o,f,sub m,r⟩

theorem transfer_index (W : Space N) (sub : M ⊆ N) (ht : Indexed N t) (it : Infinite N t)
    (idx : Indexed M A) : Indexed N A := by
  obtain ⟨am,s,sm,inf,F,fm,inj⟩ := idx
  have os := inf.1.1
  have m := sub sm
  have b : Below N A s := ⟨_,sub fm,inj⟩
  have get (x) (xm : x ∈ N) (ox : OrdinalSet x) (ini : Initial N x) (l : Below N s x) :
      Indexed N A := by
    have r := compose_injections W (sub am) m xm b l
    rcases comparable ox it.1.1 with h|h
    · exact ⟨sub am,t,ht.1,it,compose_injections W (sub am) xm ht.1 r
        (identity_below W xm h)⟩
    by_cases eq : t = x
    · subst x
      exact ⟨sub am,t,ht.1,it,r⟩
    have p := ord_cut it.1.1 ox h eq
    exact ⟨sub am,x,xm,⟨ini,fun fin => it.2 ⟨it.1.1,fin.2.2 _ p,
      fun _ k => fin.2.2 _ (ox.1 _ p _ k)⟩⟩,r⟩
  by_cases ex : ∃ x ∈ s, Below N s x
  · obtain ⟨x,⟨k,l,least⟩,_⟩ := os.least ex
    have xm := W.down m k
    exact get x xm (os.sub k) ⟨os.sub k,fun y h r => least _ h
      (compose_injections W m xm (W.down xm h) l r)⟩ l
  exact get s m os ⟨os,fun _ h r => ex ⟨_,h,r⟩⟩ (identity_below W m (fun _ k => k))

def Compatible (P : InternalForcing M) (p q : P.Conditions) :=
  ∃ r : P.Conditions, P.le r p ∧ P.le r q

def ChainCondition (P : InternalForcing M) (t : ZFSet.{u}) :=
  ∀ f ∈ M, IsFunc t P.carrier f →
    ∃ i ∈ t, ∃ j ∈ t, i ∈ j ∧ ∃ p q : P.Conditions, pair i p.val ∈ f ∧ pair j q.val ∈ f ∧
      Compatible P p q

theorem bounds_of_cc (W : Space M) (ht : Indexed M t) (rt : Regular M t) (nt : n ∈ t)
    (dn : D ∈ n) (idx : Indexed M P.carrier) (cc : ChainCondition P t) :
    BoundedChoices P t := by
  intro A am sep
  by_contra! bad
  let Z := ZFSet.sep (fun y => ∃ p ∈ P.carrier, pair y p ∈ A) t
  have v := two P.carrier_mem am
  have zm : Z ∈ M := sep_mem W ht.1 v _
    (Test.someIn W (parameter v 0) (Test.edge W input.up Slot.new (parameter v 1).up))
  have high : High t Z := by
    intro x hx
    obtain ⟨k,hk,xk⟩ := larger W (W.down ht.1 nt) nt dn ht.1 rt hx
    obtain ⟨y,yt,p,l,m⟩ := bad _ hk
    refine ⟨y,mem_sep.mpr ⟨yt,_,p.property,l⟩,?_⟩
    rcases rt.1.1.2.2 _ hk _ yt with e|e|e
    · exact rt.1.1.2.1 _ yt _ e _ xk
    · exact e ▸ xk
    exact (m e).elim
  obtain ⟨X,hx⟩ := W.power (W.prod ht.1 zm)
  let f := ranks t Z X
  have fm : f ∈ M := ranks_mem W ht.1 zm hx.1
  have fs : f ⊆ prod t Z := rel_sub
  have good : CorrectBefore Z f t := ranks_correct rt.1.1 ((hx.2 _).mpr ⟨fm,fs⟩)
  have sub : Z ⊆ t := fun _ k => (mem_sep.mp k).1
  have all (i) : i ∈ t → ∃ y, pair i y ∈ f := by
    induction i using ZFSet.inductionOn with
    | _ i ih =>
      intro it
      have fn : IsFunc i t (part i t f) := by
        refine ⟨fun _ k => (mem_inter.mp k).2,?_⟩
        intro j k
        obtain ⟨y,l⟩ := ih j k (rt.1.1.1 _ it _ k)
        exact ⟨_,part_pair.mpr ⟨l,k,sub (pair_mem_prod.mp (fs l)).2⟩,
          fun _ e => ranks_unique rt.1.1 sub good fs (part_pair.mp e).1 l⟩
      obtain ⟨z,k,b⟩ := bounded_func rt it (inter_mem W fm (W.prod (W.down ht.1 it) ht.1)) fn
      obtain ⟨y,m,l⟩ := high z k
      have up : AboveEarlier Z f i y := fun j h w u e =>
        rt.1.1.2.1 _ (sub m) _ l _ (b _ h _ (part_pair.mpr ⟨e,h,sub u⟩))
      obtain ⟨w,⟨_,⟨wz,u⟩,a⟩,_⟩ := rt.1.1.least (d := fun w => w ∈ Z ∧ AboveEarlier Z f i w)
        ⟨y,sub m,m,up⟩
      exact ⟨_,(good _ it _ wz).mpr ⟨u,fun c l q r => a _ l ⟨q,r⟩⟩⟩
  let R := pairSep (fun i p => ∃ y ∈ Z, pair i y ∈ f ∧ pair y p ∈ A) t P.carrier
  have l := (two fm am).cons zm
  have rm : R ∈ M := relation W ht.1 P.carrier_mem l _
    (Test.someIn W (parameter l 0).up.up
      ((Test.edge W Slot.new.up.up Slot.new (parameter l 1).up.up.up).and
        (Test.edge W Slot.new Slot.new.up (parameter l 2).up.up.up)))
  have ex (i) (k : i ∈ t) : ∃ p ∈ P.carrier, pair i p ∈ R := by
    obtain ⟨y,r⟩ := all _ k
    have yz := (pair_mem_prod.mp (fs r)).2
    obtain ⟨_,p,h,u⟩ := mem_sep.mp yz
    exact ⟨_,h,rel_pair.mpr ⟨k,h,y,yz,r,u⟩⟩
  obtain ⟨g,gm,gn,s⟩ := selected_fn W ht.1 idx rm ex
  obtain ⟨i,_,j,_,ij,p,q,u,w,r,rp,rq⟩ := cc g gm gn
  obtain ⟨_,_,y,k,b,c⟩ := rel_pair.mp (s _ _ u)
  obtain ⟨_,_,z,h,d,e⟩ := rel_pair.mp (s _ _ w)
  have eq := sep _ (sub k) _ (sub h) p q r c e rp rq
  have a := ranks_injective rt.1.1 good fs (eq ▸ b) d
  subst j
  exact mem_asymm ij ij

end MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
end
