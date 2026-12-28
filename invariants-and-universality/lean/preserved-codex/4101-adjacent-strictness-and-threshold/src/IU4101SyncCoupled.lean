import IU4101SyncRun
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101Sync
open IU16410 IU823FO IU4101ChartLift IU4101CodedForce IU4102 IU4103
open IU4101InternalCollapse IU4102.Native
universe u
variable {M : Model.{u}}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 3000000

variable {I L B Slots A d T P G X g F U D a W e : M.obj}
variable {B' Slots' A' d' T' Q J Y g' F' U' D' : M.obj}

theorem make_system (H : ZF M.obj) (ac : IU4101.ChoiceInside M.obj) (hw : omega M.omega)
    (sl : CutSlots M.omega I Slots) (da : d ∈ A)
    (bs : RichBanks M.omega I L B)
    (cover : ∀ i C, IU4102.val B i C → sub C A)
    (live : ∀ i C, IU4102.val B i C → ¬ void C) :
    ∃ T P G, System M.omega I L B Slots A d T P G := by
  obtain ⟨T,P,G,cc,fl,reach⟩ := cut_collapse H ac hw sl da bs.table cover live
  exact ⟨T,P,G,bs,sl,cc,fl,reach⟩

theorem make_square (H : ZF M.obj)
    (s : System M.omega I L B Slots A d T P G)
    (t : System M.omega I L B' Slots' A' d' T' Q J) :
    ∃ W K, Square P Q G J W K := by
  obtain ⟨W,K,pr,ord',fr⟩ := product_order_exists H P Q
  exact ⟨W,K,fun p r => s.collapse.2.2 r p,fun p r => t.collapse.2.2 r p,pr,ord',fr⟩

/-- Every sampled label that belongs to the opposite bank is also sampled
    by the opposite stream at that rank. No onto condition occurs here. -/
def Shares {V : Type u} [Membership V V] (F B' F' : V) : Prop :=
  ∀ i f h C k x, IU4102.val F i f → IU4102.val F' i h →
    IU4102.val B' i C → IU4102.val f k x → x ∈ C → ∃ l, IU4102.val h l x

theorem shares (idx : Index I e)
    (right : System M.omega I L B' Slots' A' d' T' Q J)
    (r : Run M.omega a I L W B Slots A T X g F U D)
    (s : Run M.omega a I L W B' Slots' A' T' Y g' F' U' D')
    (hit : BothHit X Y (MatchTo I B' Slots' e)) : Shares F B' F' := by
  intro i f h C k x fi hi' ic kx xc
  obtain ⟨ii,_,_,_,_,_,fr⟩ := (r.bank.2 i f).mp fi
  obtain ⟨_,_,b,_,ib,_,hr⟩ := (s.bank.2 i h).mp hi'
  obtain ⟨n,_,nx⟩ := (fr k x).mp kx
  have eq := read_old right.rich.table ic
  obtain ⟨t,z,tz,zx⟩ := transferred idx hit r.map r.take s.take ii nx (eq.symm ▸ xc)
  exact ⟨t,(hr t x).mpr ⟨z,read_old right.slots.slots ib ▸ tz,zx⟩⟩

def SameSamples {V : Type u} [Membership V V] (F F' i : V) : Prop :=
  ∀ f h, IU4102.val F i f → IU4102.val F' i h →
    ∀ x, (∃ k, IU4102.val f k x) ↔ ∃ l, IU4102.val h l x

theorem equal_samples (s : System M.omega I L B Slots A d T P G)
    (t : System M.omega I L B' Slots' A' d' T' Q J)
    (r : Run M.omega a I L W B Slots A T X g F U D)
    (u : Run M.omega a I L W B' Slots' A' T' Y g' F' U' D')
    (forward : Shares F B' F') (back : Shares F' B F)
    {i C : M.obj} (ic : IU4102.val B i C) (ic' : IU4102.val B' i C) :
    SameSamples F F' i := by
  intro f h fi hi' x
  obtain ⟨K,ik,fm⟩ := r.bank.maps_row fi
  obtain ⟨K',ik',hm⟩ := u.bank.maps_row hi'
  constructor
  · rintro ⟨k,kx⟩
    exact forward i f h C k x fi hi' ic' kx (unique s.rich.table ik ic ▸ (typed fm kx).2)
  · rintro ⟨k,kx⟩
    exact back i h f C k x hi' fi ic kx (unique t.rich.table ik' ic' ▸ (typed hm kx).2)

/-- Realizations through any prescribed rectangle. The extra product
    schedule can itself be any merger of internally indexed schedules. -/
theorem coupled (H : ZF M.obj) (ac : IU4101.ChoiceInside M.obj) (hw : omega M.omega)
    (lay : Layout M.omega a I L W) (idx : Index I e)
    (s : System M.omega I L B Slots A d T P G)
    (t : System M.omega I L B' Slots' A' d' T' Q J)
    {V K p q z : M.obj} (sq : Square P Q G J V K)
    (pp : p ∈ P) (qq : q ∈ Q) (zp : pair z p q)
    {Left Right Extra : Test M} (left : Schedule P G Left)
    (right : Schedule Q J Right) (extra : Schedule V K Extra) :
    ∃ Z X Y g F U D g' F' U' D',
      DirectedFilter V K Z ∧ z ∈ Z ∧ Hits Z Extra ∧ Projects Z X Y ∧
      DirectedFilter P G X ∧ p ∈ X ∧ Hits X Left ∧
      DirectedFilter Q J Y ∧ q ∈ Y ∧ Hits Y Right ∧
      Run M.omega a I L W B Slots A T X g F U D ∧
      Run M.omega a I L W B' Slots' A' T' Y g' F' U' D' ∧
      Shares F B' F' ∧ Shares F' B F ∧
      ∀ i C, IU4102.val B i C → IU4102.val B' i C → SameSamples F F' i := by
  have a₁ := matching (s.canFill H hw) (t.canFill H hw) t.collapse.frame e
  have a₂ := matching (t.canFill H hw) (s.canFill H hw) s.collapse.frame e
  obtain ⟨Z,X,Y,zf,zz,proj,xf,px,hx,yf,qy,hy,xy,yx,ext⟩ := meet_square H ac hw sq pp qq zp
    ((s.schedule H hw e).combine left) ((t.schedule H hw e).combine right) a₁ a₂ extra
  obtain ⟨xv,xh⟩ := split_hits hx
  obtain ⟨yv,yh⟩ := split_hits hy
  obtain ⟨g,F,U,D,r⟩ := run_of_hits H hw lay idx s xf xv
  obtain ⟨g',F',U',D',u⟩ := run_of_hits H hw lay idx t yf yv
  have l := shares idx t r u xy
  have m := shares idx s u r yx
  exact ⟨Z,X,Y,g,F,U,D,g',F',U',D',zf,zz,ext,proj,xf,px,xh,yf,qy,yh,r,u,l,m,
    fun _ _ => equal_samples s t r u l m⟩

/-- Force a specified ground separator on the first side. Every
    subsequent run sees it, while a bank omitting it cannot see it. -/
theorem distinguish (s : System M.omega I L B Slots A d T P G)
    (t : System M.omega I L B' Slots' A' d' T' Q J)
    {i C C' x p : M.obj} (ic : IU4102.val B i C) (ic' : IU4102.val B' i C')
    (xc : x ∈ C) (miss : x ∉ C') (pp : p ∈ P) :
    ∃ r, r ∈ P ∧ Below G r p ∧
      ∀ X Y g F U D g' F' U' D', r ∈ X →
      Run M.omega a I L W B Slots A T X g F U D →
      Run M.omega a I L W B' Slots' A' T' Y g' F' U' D' →
      ¬ SameSamples F F' i := by
  have ii := (typed s.rich.table ic).1
  obtain ⟨b,ib⟩ := total s.slots.slots ii
  obtain ⟨r,rp,rle,k,n,kn,nx⟩ := s.reach i b C x ib ic xc p pp
  refine ⟨r,rp,rle,?_⟩
  intro X Y g F U D g' F' U' D' rx u v eq
  obtain ⟨f,fi⟩ := total u.bank.1 ii
  obtain ⟨h,hi'⟩ := total v.bank.1 ii
  obtain ⟨_,_,b',_,ib',_,fr⟩ := (u.bank.2 i f).mp fi
  have eb := unique s.slots.slots ib' ib
  subst b'
  have fk := (fr k x).mpr ⟨n,kn,(u.take n x).mpr ⟨r,rx,nx⟩⟩
  obtain ⟨l,lx⟩ := (eq f h fi hi' x).mp ⟨k,fk⟩
  obtain ⟨K,ik,hm⟩ := v.bank.maps_row hi'
  exact miss (unique t.rich.table ik ic' ▸ (typed hm lx).2)

end IU4101Sync
