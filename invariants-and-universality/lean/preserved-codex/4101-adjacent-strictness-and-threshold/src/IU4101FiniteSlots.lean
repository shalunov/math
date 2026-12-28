import IU4101Completion
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101Sync
open IU4102 IU4103 IU4103.Form IU4102.Native IU4101CodedForce IU4101InternalCollapse
universe u
variable {V : Type u} [Membership V V]

def Covered (h n p : V) := ∀ k, k ∈ n → ∃ j y, val h k j ∧ val p j y

def coveredF (h n p : Nat) : F :=
  .all (.imp (.mem 0 (n+1))
    (ex (ex (both (valF (h+3) 2 1) (valF (p+3) 1 0)))))

theorem coveredS (s : Nat → V) (h n p : Nat) :
    sat (coveredF h n p) s ↔ Covered (s h) (s n) (s p) := by
  simp only [coveredF,Covered,sat,exS,andS,valS,push]

variable {w a I L W B Slots A T X g F U D P G d : V}

theorem Run.cover (run : Run w a I L W B Slots A T X g F U D)
    (H : ZF V) (hw : omega w) (sys : System w I L B Slots A d T P G)
    (fil : DirectedFilter P G X) {h : V} (hm : maps h w w) :
    ∀ n, n ∈ w → ∃ p, p ∈ X ∧ Covered h n p := by
  obtain ⟨Bad,bad⟩ := sep H w (fun n => ¬ ∃ p, p ∈ X ∧ Covered h n p)
    (.imp (ex (both (.mem 0 2) (coveredF 3 1 0))) .bot) (push X fun _ => h)
    (by intros; simp only [sat,exS,andS,coveredS,push])
  intro n nw
  apply Classical.byContradiction
  intro no
  obtain ⟨m,mb,min⟩ := H.2.1 Bad (fun z => z n ((bad n).mpr ⟨nw,no⟩))
  obtain ⟨mw,fail⟩ := (bad m).mp mb
  apply fail
  obtain ⟨j,mj⟩ := total hm mw
  obtain ⟨x,jx⟩ := total run.map (typed hm mj).2
  obtain ⟨p,px,pj⟩ := (run.take j x).mp jx
  rcases natCases H hw m mw with z|⟨i,iw,si⟩
  · exact ⟨p,px,fun k km => (z k km).elim⟩
  obtain ⟨q,qx,prev⟩ := Classical.byContradiction
    (fun e : ¬ ∃ q, q ∈ X ∧ Covered h i q => min i (succMem si) ((bad i).mpr ⟨iw,e⟩))
  obtain ⟨t,it⟩ := total hm iw
  obtain ⟨y,ty⟩ := total run.map (typed hm it).2
  obtain ⟨s,sx,st⟩ := (run.take t y).mp ty
  obtain ⟨r,rx,rq,rs⟩ := fil.2 q s qx sx
  refine ⟨r,rx,?_⟩
  intro k km
  rcases (si k).mp km with ki|rfl
  · obtain ⟨u,z,ku,uz⟩ := prev k ki
    exact ⟨u,z,ku,valSub ((sys.collapse.2.2 r q).mp rq).2.2 uz⟩
  exact ⟨t,y,it,valSub ((sys.collapse.2.2 r s).mp rs).2.2 st⟩

theorem Run.fixed_first (run : Run w a I L W B Slots A T X g F U D)
    (H : ZF V) (hw : omega w) (sys : System w I L B Slots A d T P G)
    (fil : DirectedFilter P G X) {i f x m : V} (fi : val F i f)
    (hit : FirstReadback f w x m) :
    Stable w a I L W B Slots X (fun E _ _ => ∃ f', val E i f' ∧ FirstReadback f' w x m) := by
  obtain ⟨ii,_,h,_,ih,rd⟩ := (run.bank.2 i f).mp fi
  obtain ⟨l,lw,sl⟩ := hw.1.2 m hit.1
  obtain ⟨p,px,all⟩ := run.cover H hw sys fil (typed sys.slots.slots ih).2 l lw
  refine ⟨p,px,?_⟩
  intro t E _ _ pt c
  obtain ⟨f',if'⟩ := total c.1.1 ii
  obtain ⟨_,_,h',_,ih',rd'⟩ := (c.1.2 i f').mp if'
  have e := unique sys.slots.slots ih' ih
  subst h'
  have eq (k : V) (kl : k ∈ l) : val f k x ↔ val f' k x := by
    obtain ⟨j,y,kj,jy⟩ := all k kl
    have vy := (rd.2 k y).mpr ⟨j,kj,(run.take j y).mpr ⟨p,px,jy⟩⟩
    have vy' := (rd'.2 k y).mpr ⟨j,kj,valSub pt jy⟩
    exact ⟨fun v => unique rd.1 vy v ▸ vy',fun v => unique rd'.1 vy' v ▸ vy⟩
  exact ⟨f',if',hit.1,(eq m (succMem sl)).mp hit.2.1,
    fun k km u => hit.2.2 k km ((eq k ((sl k).mpr (.inl km))).mpr u)⟩

end IU4101Sync
