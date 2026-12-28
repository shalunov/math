import IU4101SyncPad
import IU4101SyncMeet
import IU4101ScheduledCut
import IU4101RichRaw
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101Sync
open IU16410 IU823FO IU4101ChartLift IU4101CodedForce IU4102 IU4103
open IU4101InternalCollapse IU4102.Native
universe u
variable {M : Model.{u}}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 3000000

structure Run {V : Type u} [Membership V V] (w a I L W B Slots A T X g F U D : V) : Prop where
  map : maps g w A
  take : ∀ n x, IU4102.val g n x ↔ ∃ p, p ∈ X ∧ IU4102.val p n x
  legal : ∀ n x, IU4102.val g n x → IU4102.val T n x
  bank : BankRead g w I B Slots F
  physical : PhysicalTable w a L W I F U
  raw : RawAddressData w a D
  rows : ∀ i R, i ∈ I → (IU4102.val D i R ↔ SyncRow w L F U i R)
  pad : ∀ i R k x, i ∉ I → IU4102.val D i R → IU4102.val R k x →
    ((∃ j, IU4102.succ j i) → void x) ∧
      ((void i ∨ lim i) → ∀ n y, IU4102.val x n y → void y)

structure System {V : Type u} [Membership V V] (w I L B Slots A d T P G : V) : Prop where
  rich : RichBanks w I L B
  slots : CutSlots w I Slots
  collapse : CutCollapse w A Slots d B T P G
  fill : ∃ f, maps f w A ∧ ∀ n x, IU4102.val f n x → IU4102.val T n x
  reach : ∀ i h C x, IU4102.val Slots i h → IU4102.val B i C → x ∈ C →
    ∀ p, p ∈ P → ∃ q, q ∈ P ∧ Below G q p ∧ ∃ j n, IU4102.val h j n ∧ IU4102.val q n x

variable {I L B Slots A d T P G X g F U D a W e : M.obj}

theorem System.canFill (H : ZF M.obj) (hw : omega M.omega)
    (sys : System M.omega I L B Slots A d T P G) :
    CanFill P G I B Slots := by
  obtain ⟨f,fm,ft⟩ := sys.fill
  have c := sys.collapse
  refine ⟨fun p q qp => ((c.2.2 q p).mp qp).2.2,?_,?_⟩
  · intro k p kw pp
    obtain ⟨q,qg,pq,h⟩ := typed_domain_dense H hw ((c.2.1 p).mp pp) kw fm ft
    have qP := (c.2.1 q).mpr qg
    exact ⟨q,qP,(c.2.2 q p).mpr ⟨qP,pp,pq⟩,h⟩
  · intro i x p ii xb pp
    exact sys.reach i _ _ x (legal_read_old sys.slots.slots ii)
      (legal_read_old sys.rich.table ii) xb p pp

theorem System.schedule (H : ZF M.obj) (hw : omega M.omega)
    (sys : System M.omega I L B Slots A d T P G) (e : M.obj) :
    Schedule P G (Visits I B Slots e) :=
  visits (sys.canFill H hw) sys.collapse.frame e

theorem gathered (H : ZF M.obj) (hw : omega M.omega)
    (sys : System M.omega I L B Slots A d T P G)
    (fil : DirectedFilter P G X) (hit : Hits X (Visits I B Slots e)) :
    ∃ g F, maps g M.omega A ∧
      (∀ n x, IU4102.val g n x ↔ ∃ p, p ∈ X ∧ IU4102.val p n x) ∧
      (∀ n x, IU4102.val g n x → IU4102.val T n x) ∧
      BankRead g M.omega I B Slots F := by
  have c := sys.collapse
  obtain ⟨g,gm,gr,gt⟩ := typed_collapse_union H hw
    (fun p px => (c.2.1 p).mp (fil.1 p px)) (by
      intro p q px qx
      obtain ⟨r,rx,rp,rq⟩ := fil.2 p q px qx
      exact ⟨r,rx,((c.2.2 r p).mp rp).2.2,((c.2.2 r q).mp rq).2.2⟩) (by
      intro k kw
      obtain ⟨p,px,b,kb,_⟩ := hit (cp ⟨k,kw⟩ 0)
      rw [lo_cp] at kb
      exact ⟨p,b,px,kb⟩)
  obtain ⟨F,read⟩ := slot_bank_table H gm sys.rich.table sys.slots.slots (by
    intro i C h n k x ic ih nk kx
    exact (bank_allowed_exact sys.rich.table sys.slots.disjoint ic ih nk).mp
      (((c.1 k x).mp (gt k x kx)).2))
  exact ⟨g,F,gm,gr,gt,read⟩

theorem digit_seen (idx : Index I e)
    (space : SpacedLadders M.omega a L) (ia : sub I a)
    (sys : System M.omega I L B Slots A d T P G)
    (hit : Hits X (Visits I B Slots e))
    (gm : maps g M.omega A)
    (gr : ∀ n x, IU4102.val g n x ↔ ∃ p, p ∈ X ∧ IU4102.val p n x)
    (tab : BankRead g M.omega I B Slots F) :
    ∀ i f k b n x, IU4102.val F i f → lim i → IU4102.val f k b → IU4102.val b n x →
      ∃ j t d, rel L i n j ∧ IU4102.val F j t ∧ d ∈ M.omega ∧ IU4102.val t d x := by
  intro i f k b n x fi li kb nx
  obtain ⟨ii,C,h,ic,_,fm,fr⟩ := (tab.2 i f).mp fi
  obtain ⟨r,_,rb⟩ := (fr k b).mp kb
  obtain ⟨bf,path⟩ := sys.rich.paths i C ic li b (typed fm kb).2
  have nw := (typed bf nx).1
  obtain ⟨j,nj⟩ := (space.omegaSlots i (ia i ii) li n).mpr nw
  obtain ⟨K,jk,xk⟩ := path n j x nj nx
  have ji := (typed sys.rich.table jk).1
  obtain ⟨p,b',px,rp,seek⟩ := visit_hit idx hit ji (typed gm rb).1 nw
  have eq := unique gm ((gr r b').mpr ⟨p,px,rp⟩) rb
  subst b'
  rw [read_old bf nx] at seek
  obtain ⟨t,jt⟩ := total tab.1 ji
  obtain ⟨_,K',u,_,ju,tm,tr⟩ := (tab.2 j t).mp jt
  have eqK := read_old sys.rich.table jk
  have equ := read_old sys.slots.slots ju
  obtain ⟨l,z,lz,zx⟩ := seek ji (eqK.symm ▸ xk)
  have tx := (tr l x).mpr ⟨z,equ ▸ lz,(gr z x).mpr ⟨p,px,zx⟩⟩
  exact ⟨j,t,l,nj,jt,(typed tm tx).1,tx⟩

structure Layout {V : Type u} [Membership V V] (w a I L W : V) : Prop where
  ordI : ord I
  bound : sub I a
  lad : ladder w a L
  space : SpacedLadders w a L
  bank : PhysicalWordBijections w a L W

theorem run_of_hits (H : ZF M.obj) (hw : omega M.omega)
    (lay : Layout M.omega a I L W) (idx : Index I e)
    (sys : System M.omega I L B Slots A d T P G)
    (fil : DirectedFilter P G X) (hit : Hits X (Visits I B Slots e)) :
    ∃ g F U D, Run M.omega a I L W B Slots A T X g F U D := by
  obtain ⟨g,F,gm,gr,gt,tab⟩ := gathered H hw sys fil hit
  have seen := digit_seen idx lay.space lay.bound sys hit gm gr tab
  obtain ⟨U,C,phys,raw,rv⟩ :=
    sync_physical_raw H hw lay.ordI lay.lad lay.space lay.bank sys.rich tab seen
  obtain ⟨D,dr,rd,pad⟩ := pad_raw H hw lay.bound raw
  exact ⟨g,F,U,D,gm,gr,gt,tab,phys,dr,
    fun i R ii => (rd i R ii).trans ((rv i R).trans (and_iff_right ii)),pad⟩

theorem through (H : ZF M.obj) (ac : IU4101.ChoiceInside M.obj) (hw : omega M.omega)
    (lay : Layout M.omega a I L W) (idx : Index I e)
    (sys : System M.omega I L B Slots A d T P G)
    {p : M.obj} (pp : p ∈ P) {Extra : Test M} (extra : Schedule P G Extra) :
    ∃ X g F U D, DirectedFilter P G X ∧ p ∈ X ∧ Hits X Extra ∧
      Run M.omega a I L W B Slots A T X g F U D := by
  obtain ⟨X,fil,px,hits⟩ := meet_schedule H ac hw sys.collapse.frame pp
    ((sys.schedule H hw e).combine extra)
  obtain ⟨hit,ex⟩ := split_hits hits
  obtain ⟨g,F,U,D,run⟩ := run_of_hits H hw lay idx sys fil hit
  exact ⟨X,g,F,U,D,fil,px,ex,run⟩

end IU4101Sync
